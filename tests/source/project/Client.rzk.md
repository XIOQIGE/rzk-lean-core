# Imported identity

This example applies the identity from the preceding module. The following
malformed declaration is an example in prose.

def @ [j] : Π (T : U j) (z : T), T := λ (B : U j) (y : B), id [j] B y

```text
import Missing
def @
```

```rzk
import Base
```

The client uses its own names for the level and the two telescopes.

```rzk
def use [j] : Π (T : U j) (z : T), T := λ (B : U j) (y : B), id [j] B y
```
