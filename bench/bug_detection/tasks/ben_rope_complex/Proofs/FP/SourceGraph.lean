import bench.bug_detection.tasks.ben_rope_complex.Proofs.FP.ComplexSource
import bench.bug_detection.tasks.ben_rope_complex.Proofs.FP.ProductNegation

namespace VeriTile.Triton.FP.RopeComplex
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RotaryPair (Carrier toSingle offset inputAt)
noncomputable section
set_option maxRecDepth 12500
set_option maxHeartbeats 9500000
set_option linter.unusedSimpArgs false

theorem multiply (rest : Algebra Carrier) (a b : Carrier) :
    (model rest).binary (some .fp32) .real .mul a b =
      .sf (FP.mul .ieeeValue (toSingle a) (toSingle b)) := rfl

theorem negate (rest : Algebra Carrier) (a : Carrier) :
    (model rest).unary (some .fp32) (.neg .real) a = .sf (toSingle a).neg := rfl

theorem add (rest : Algebra Carrier) (a b : Carrier) :
    (model rest).binary (some .fp32) .real .add a b =
      .sf (FP.add .ieeeValue (toSingle a) (toSingle b)) := rfl

theorem subtract (rest : Algebra Carrier) (a b : Carrier) :
    (model rest).binary (some .fp32) .real .sub a b =
      .sf (FP.sub .ieeeValue (toSingle a) (toSingle b)) := rfl

theorem matched_products (rest : Algebra Carrier) (x co z si : Carrier) :
    (model rest).binary (some .fp32) .real .add
      ((model rest).binary (some .fp32) .real .mul x co)
      ((model rest).binary (some .fp32) .real .mul ((model rest).unary (some .fp32) (.neg .real) z) si) =
    (model rest).binary (some .fp32) .real .sub
      ((model rest).binary (some .fp32) .real .mul x co)
      ((model rest).binary (some .fp32) .real .mul z si) := by
  simp only [multiply, negate, add, subtract, toSingle, subtract_product]

theorem same_result (rest : Algebra Carrier) (sequence : Nat) (s : State Carrier) (r j : Nat) :
    result (model rest) Bool.false sequence s r j = result (model rest) Bool.true sequence s r j := by
  by_cases active : j<128 <;> by_cases first : j<64 <;>
    simp only [result, RotaryPair.scalarResult, RotaryPair.rotationHalf, RotaryPair.rotationPeer,
      RotaryPair.rotateFirst, RotaryPair.activeWidth, Bool.false_eq_true, decide_eq_true_eq,
      ↓reduceIte, active, first, if_true, if_false, matched_products]

theorem same_memory (rest : Algebra Carrier) (rows sequence : Nat) (s : State Carrier) :
    (execution (model rest) Bool.false rows sequence s).val.mem =
      (execution (model rest) Bool.true rows sequence s).val.mem := by
  rw [execution_mem,execution_mem]
  simp only [same_result]

theorem outside_writes (M : Algebra Carrier) (candidate : Bool) (rows sequence : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat)
    (outside : region ≠ "out" ∨ ∀ i : TileIndex [rows,128], off ≠ offset i) :
    (execution M candidate rows sequence s).val.mem region off = s.mem region off := by
  rw [execution_mem]
  apply State.scatter_frame
  rcases outside with h|h
  · exact Or.inl h
  · exact Or.inr (fun i _=>h i)

theorem run_pair (rest : Algebra Carrier) (rows sequence : Nat) (s : State Carrier) :
    ∃ l r, run (model rest) (source Bool.false rows sequence).surfaceBody s=some l ∧
      run (model rest) (source Bool.true rows sequence).surfaceBody s=some r ∧ l.mem=r.mem ∧
      (∀ (region : RegionName) (off : Nat), (region ≠ "out" ∨ ∀ i : TileIndex [rows,128], off ≠ offset i) →
        l.mem region off=s.mem region off ∧ r.mem region off=s.mem region off) := by
  refine ⟨(execution (model rest) Bool.false rows sequence s).val,
    (execution (model rest) Bool.true rows sequence s).val,
    (execution (model rest) Bool.false rows sequence s).property,
    (execution (model rest) Bool.true rows sequence s).property,same_memory rest rows sequence s,?_⟩
  intro region off outside
  exact ⟨outside_writes _ Bool.false rows sequence s region off outside,
    outside_writes _ Bool.true rows sequence s region off outside⟩

#axiomsClean matched_products
#axiomsClean same_result
#axiomsClean same_memory
#axiomsClean outside_writes
#axiomsClean run_pair
end
end VeriTile.Triton.FP.RopeComplex
