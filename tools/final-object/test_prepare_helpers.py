"""Offline tests. The fixtures contain no external research code."""

import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import prepare_helpers as helpers


class HelpersTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.archive = Path(tmp.name)
        self.out = self.archive / "helpers"
        self.rows = []
        for issue, number, name, _ in helpers.INPUTS:
            source = f"raise RuntimeError('never run {number}')\n"
            digest = hashlib.sha256(source.encode()).hexdigest()
            self.rows.append((issue, number, name, digest))
            comment = dict(id=number, issue_url=helpers.API.split("/comments/")[0] + f"/{issue}",
                           body=f"Note\r\n~~~python\r\n{source.strip()}\r\n~~~\r\n"
                                "~~~python\nignore this block\n~~~")
            self.path(number).write_text(json.dumps(comment), encoding="utf-8")

    def path(self, number):
        return self.archive / f"{number}.json"

    def prepare(self):
        with patch.object(helpers, "INPUTS", self.rows), patch.object(helpers, "urlopen") as net:
            helpers.prepare(self.out, self.archive)
            net.assert_not_called()

    def test_extract_without_running_or_overwriting(self):
        self.prepare()
        for _, _, name, digest in self.rows:
            self.assertEqual(hashlib.sha256((self.out / name).read_bytes()).hexdigest(), digest)
        with self.assertRaises(FileExistsError):
            self.prepare()

    def test_changed_second_input(self):
        path = self.path(self.rows[1][1])
        path.write_bytes(path.read_bytes().replace(b"never run", b"changed"))
        with self.assertRaisesRegex(ValueError, "unexpected content"):
            self.prepare()
        self.assertFalse(self.out.exists())

    def test_swapped(self):
        self.path(self.rows[1][1]).write_bytes(self.path(self.rows[0][1]).read_bytes())
        with self.assertRaisesRegex(ValueError, "wrong source"):
            self.prepare()
        self.assertFalse(self.out.exists())

    def test_missing(self):
        self.path(self.rows[1][1]).unlink()
        with self.assertRaises(FileNotFoundError):
            self.prepare()
        self.assertFalse(self.out.exists())

    def test_pins_match_generator(self):
        generator = Path(__file__).with_name("generate.py").read_text(encoding="utf-8")
        for _, _, _, digest in helpers.INPUTS:
            self.assertIn(digest, generator)
