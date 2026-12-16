import RzkSource.C1

/-!
# Installed ordered C1v1 projects

Both installed C1v1 output modes call the same byte processor. The complete
ledger retains the checked entries in manifest order, together with their
source-bound keys, dependency paths and actual proof and conversion occurrences.
-/

namespace RzkSource.C1.OrderedProject

open RzkCore (DeclarationKey)

def check (manifest : ByteArray) (payloads : List (String × ByteArray)) :
    Except Rejection ProjectResult :=
  processDetailed manifest payloads

def entries (p : ProjectResult) : List (Entry p.signature) :=
  p.prior ++ [p.client]

/-- The verified forest stays on the entry. This ledger projects its two
certificate kinds and the source dependencies without a second run. -/
structure RowLedger where
  key : DeclarationKey
  dependencies : DependencyTrace
  footprint : RzkCore.C1.Footprint.Report

def rowLedger (entry : Entry h) : RowLedger :=
  ⟨entry.key, entry.result.trace, entry.result.evidence.report⟩

def ledger (p : ProjectResult) : List RowLedger :=
  (entries p).map rowLedger

end RzkSource.C1.OrderedProject
