import RzkSource.Functions.Check
import RzkSource.Functions.Enclosing

/-! Prepare an enclosing certificate from a local declaration.
The caller chooses the earlier declaration. No file import or source
identity follows from this operation. -/

namespace RzkSource.Functions.Enclosing
open RzkCore RzkSource.Synthesis

-- Re-form the result in the smaller context. The formation proof from
-- under the discharged binder has the wrong indices and cannot be reused.
private def collect (s : Scope) (ds : Allowed .paths s.context) (result : Ty)
    (r : NamedSubstitution.Request) (bs : List Binding) (ty tm : Expr) :
    Except Diagnostic (Input × Level × List Level) :=
  match bs, ty, tm with
  | [], .pi A B, .lam D t => do
    unless A = r.domain ∧ D = A ∧ B = r.codomain ∧ t = r.body do
      throw ⟨result.span.start, "the selected binder differs from the local declaration"⟩
    let a ← form s ds result r.resultType
    return (⟨[], r, a.level, a.proof⟩, a.level, a.levels)
  | b :: rest, .pi A B, .lam D t => do
    unless D = A do throw ⟨b.annotation.span.start, "lambda annotation disagrees with product"⟩
    let a ← form s ds b.annotation A
    let next : Scope := ⟨A :: s.types, core (.extend A a.level) [s.context, a.proof]⟩
    let (inner, k, levels) ← collect next (.extend ds a.direct) result r rest B t
    let outer := {inner with frames := ⟨A, a.level, a.proof⟩ :: inner.frames}
    let j := Ordinary.principal a.level k
    return (outer, j, a.levels ++ .max a.level k :: j :: levels)
  | _, _, _ => throw ⟨result.span.start, "expected a final parameter"⟩
termination_by structural bs

/-- Prepare the candidate instance and certificate by instantiating
the final parameter of a checked local paths file. The result must
still pass ordered verification by `run`. -/
def prepare {bytes v h sourceRule} (localFile : ProfileChecked .paths bytes v h sourceRule)
    (earlier : DeclarationInstance) (source : DeclarationId) :
    Except Diagnostic (DeclarationInstance × Input) := do
  let d := localFile.decl
  let fail := Diagnostic.mk d.result.span.start "expected a closed dependency at the final domain"
  let .hasType ⟨[], [], []⟩ value domain := earlier.instanceData.judgment | throw fail
  let bs := d.domains.dropLast
  let some r := NamedSubstitution.extract earlier.key value bs.length localFile.bodyProof | throw fail
  unless domain = r.domain do throw fail
  let (i, _, levels) ← collect ⟨[], core .base⟩ .base d.result r bs localFile.claim.type localFile.claim.body
  return (⟨source, [], signature levels, bounded v h i.claim⟩, i)

end RzkSource.Functions.Enclosing
