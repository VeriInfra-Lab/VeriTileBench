import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidatePosition
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferencePosition
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.AngleOuterCode
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.AngleWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceOuter

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (model witnessRest arithmetic dot_zero_literal indexed_loop fp read_fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (scalar values)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd
open AngleOuterCode

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
attribute [local irreducible] TileShape.allIndices

private abbrev primitive (rest : Algebra Word) := witnessRest (AngleWords.profile rest)
private abbrev frequency := CandidatePosition.frequency
private abbrev angle := CandidatePosition.firstAngle
private def position (shifted : Bool) : FP.Value .fp32 :=
  FP.round .fp32 .ieeeValue (ReferencePosition.Shift.offset shifted : Rat)

private theorem first_product : ∀ (shifted : Bool) (lane : Fin 32),
    FP.add .ieeeValue zero32 (FP.mul .ieeeValue (frequency lane) (position shifted)) =
      angle shifted lane := by
  decide +kernel

private def address {m n : Nat} (i : TileIndex [m,n]) : Nat := i.1.val * 128 + i.2.1.val

private theorem injective_address (rows cols : Nat) (fits : cols ≤ 128) :
    Function.Injective (@address rows cols) := by
  intro a b same
  dsimp only [address] at same
  have atA := a.2.1.isLt
  have atB := b.2.1.isLt
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private theorem one_lane_value {m n : Nat} (rest : Algebra Word) (shifted : Bool)
    (lhs : Values Word .real [m,1]) (rhs : Values Word .real [1,n]) (i : TileIndex [m,n]) (f : Fin 32)
    (left : lhs (i.1,0,PUnit.unit) = store32 (frequency f))
    (right : rhs (0,i.2.1,PUnit.unit) = store32 (position shifted)) :
    Cell.mk .real (values (scalar (arithmetic rest)) .fp32 .fp32 [] lhs rhs i) = fp (angle shifted f) := by
  rcases i with ⟨row,col,⟨⟩⟩
  simp only [values, List.finRange_succ, List.finRange_zero, List.map_nil,
    List.foldl_cons, List.foldl_nil, left, right, dot_zero_literal]
  exact congrArg fp (first_product shifted f)

private def lhsValues (rows : Nat) (s : State Word) : Values Word .real [rows,1] := fun j =>
  (s.mem "vmul_7" (j.1.val % 32)).read .real

private def rhsValues (cols : Nat) (s : State Word) : Values Word .real [1,cols] := fun j =>
  (s.mem "vto_copy_16" (j.2.1.val % 128)).read .real

private def loopAddress (group : Nat) {rows cols : Nat} (i : TileIndex [rows,cols]) : Nat :=
  group * 4096 + i.1.val * 128 + i.2.1.val

private theorem loopAddress_zero {rows cols : Nat} (i : TileIndex [rows,cols]) :
    loopAddress 0 i = address i := by
  simp [loopAddress, address]

private theorem work_word (M : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : Axes rows cols s) (colsFit : cols ≤ 128) (i : TileIndex [rows,cols]) :
    (work M rows cols s 0 axes).val.mem "vbmm" (address i) =
      Cell.mk .real (values (scalar (arithmetic M)) .fp32 .fp32 [] (lhsValues rows s) (rhsValues cols s) i) := by
  let value (j : TileIndex [rows,cols]) :=
    Cell.mk .real (values (scalar (arithmetic M)) .fp32 .fp32 [] (lhsValues rows s) (rhsValues cols s) j)
  have injective : Function.Injective (@loopAddress 0 rows cols) := by
    intro x y equal
    simp only [loopAddress_zero] at equal
    exact injective_address rows cols colsFit equal
  rw [← loopAddress_zero]
  exact State.scatter_readback "vbmm" (loopAddress 0) value _ i injective

private theorem first_token_word (rest : Algebra Word) (shifted : Bool) (rows cols : Nat) (s : State Word)
    (axes : Axes rows cols s) (rowsFit : rows ≤ 32) (colsFit : cols ≤ 128) (i : TileIndex [rows,cols])
    (origin : i.2.1.val = 0)
    (coefficients : ∀ f : Fin 32, s.mem "vmul_7" f.val = fp (frequency f))
    (token : s.mem "vto_copy_16" 0 = fp (position shifted)) :
    (work (primitive rest) rows cols s 0 axes).val.mem "vbmm" (address i) = fp (angle shifted ⟨i.1.val, i.1.isLt.trans_le rowsFit⟩) := by
  refine (work_word (primitive rest) rows cols s axes colsFit i).trans ?_
  let f : Fin 32 := ⟨i.1.val,i.1.isLt.trans_le rowsFit⟩
  apply one_lane_value (primitive rest) shifted (lhsValues rows s) (rhsValues cols s) i f
  · change (s.mem "vmul_7" (i.1.val % 32)).read .real = _
    rw [Nat.mod_eq_of_lt f.isLt, coefficients f, read_fp]
  · change (s.mem "vto_copy_16" (i.2.1.val % 128)).read .real = _
    rw [origin, Nat.zero_mod, token, read_fp]

attribute [local irreducible] prepare work in
private theorem execute_at (rest : Algebra Word) (shifted : Bool) (limits : RegionName → Nat) (rows cols : Nat)
    (rowsFit : rows ≤ 32) (colsFit : cols ≤ 128) (colsPositive : 0 < cols) (s : State Word)
    (readFreq : 32 ≤ limits "vmul_7") (readTok : 128 ≤ limits "vto_copy_16") (out : 4096 ≤ limits "vbmm")
    (coefficients : ∀ f : Fin 32, s.mem "vmul_7" f.val = fp (frequency f))
    (token : s.mem "vto_copy_16" 0 = fp (position shifted)) :
    ∃ t, Trace (model (primitive rest)) limits (code rows cols).surfaceBody s t ∧
      (∀ i (inside : i < rows), t.mem "vbmm" (i * 128) = fp (angle shifted ⟨i,inside.trans_le rowsFit⟩)) := by
  let m := primitive rest
  let a := prepare m rows cols s
  let axes := prepared m rows cols s
  let t := work m rows cols a.val 0 axes
  have boot : Trace (model m) limits (start rows cols) s a.val :=
    ⟨a.property, safePrepare m rows cols s limits⟩
  have unchanged : a.val.mem = s.mem := by unfold a prepare; rfl
  have phase : Trace (model m) limits (body rows cols) (a.val.setReg "r22_group" .nat [] (fun _ => 0)) t.val :=
    ⟨t.property, safeWork m rows cols a.val 0 axes limits rowsFit colsFit (by decide) readFreq readTok out⟩
  have words (i : Nat) (inside : i < rows) :
      t.val.mem "vbmm" (i * 128) = fp (angle shifted ⟨i,inside.trans_le rowsFit⟩) := by
    let index : TileIndex [rows,cols] := (⟨i,inside⟩,⟨0,colsPositive⟩,PUnit.unit)
    have same : address index = i * 128 := by simp [address,index]
    rw [← same]
    exact first_token_word rest shifted rows cols a.val axes rowsFit colsFit index rfl
      (fun g => by rw [unchanged]; exact coefficients g) (by rw [unchanged]; exact token)
  let bound (g : Nat) (u : State Word) := (g = 0 → u = a.val) ∧ (g = 1 → u = t.val)
  have initially : bound 0 a.val := ⟨fun _ => rfl, fun impossible => False.elim (by omega)⟩
  have step (g : Nat) (u : State Word) (inside : g < 1) (actual : bound g u) :
      ∃ v, Trace (model m) limits (body rows cols) (u.setReg "r22_group" .nat [] (fun _ => g)) v ∧
        bound (g + 1) v := by
    have first : g = 0 := by omega
    have prior := actual.1 first
    subst g
    subst u
    exact ⟨t.val, phase, ⟨fun impossible => False.elim (by omega), fun _ => rfl⟩⟩
  obtain ⟨v, loop, checked⟩ := indexed_loop (model m) limits "r22_group" 1 (body rows cols)
    bound a.val initially step
  have final := checked.2 rfl
  subst v
  rw [split]
  exact ⟨t.val, boot.concat loop, words⟩

private def names : Renaming :=
  ⟨(List.formPerm (["r22_group", "r24_group"] : List RegName))
    |>.trans (List.formPerm (["r22_col", "r24_col"] : List RegName))
    |>.trans (List.formPerm (["r22_lane", "r24_lane"] : List RegName))
    |>.trans (List.formPerm (["r22_left", "r24_left"] : List RegName))
    |>.trans (List.formPerm (["r22_right", "r24_right"] : List RegName))
    |>.trans (List.formPerm (["r22_row", "r24_row"] : List RegName))
    |>.trans (List.formPerm (["r22_value", "r24_value"] : List RegName)),
    Equiv.refl _⟩

private theorem concrete : ProgramCorrespondence names (code 32 128).surfaceBody
    ((SourceLayout.referenceBody Bool.false).drop 118 |>.take 4) := by
  prove_register_correspondence

private theorem source (shifted : Bool) : ProgramCorrespondence names (code 32 128).surfaceBody
    ((SourceLayout.referenceBody shifted).drop 118 |>.take 4) := by
  cases shifted <;> exact concrete

theorem execute (rest : Algebra Word) (shifted : Bool) (limits : RegionName → Nat) (s : State Word)
    (readFreq : 32 ≤ limits "vmul_7") (readTok : 128 ≤ limits "vto_copy_16") (out : 4096 ≤ limits "vbmm")
    (coefficients : ∀ f : Fin 32, s.mem "vmul_7" f.val = fp (frequency f))
    (token : s.mem "vto_copy_16" 0 = fp (position shifted)) :
    ∃ t, Trace (model (primitive rest)) limits ((SourceLayout.referenceBody shifted).drop 118 |>.take 4) s t ∧
      (∀ f : Fin 32, t.mem "vbmm" (f.val * 128) = fp (angle shifted f)) := by
  let initial := relabel names.symm s
  have coefficientRead (f : Fin 32) := relabel_mem names.symm s "vmul_7" f.val
  have tokenRead := relabel_mem names.symm s "vto_copy_16" 0
  obtain ⟨t, checked, words⟩ := execute_at rest shifted limits 32 128 (Nat.le_refl _) (Nat.le_refl _)
    (by decide) initial readFreq readTok out
    (fun f => (coefficientRead f).trans (coefficients f)) (tokenRead.trans token)
  obtain ⟨ran, safe⟩ := (source shifted).transfer (model (primitive rest)) limits s t checked.ran checked.safe
  refine ⟨relabel names t, ⟨ran, safe⟩, ?_⟩
  intro f
  exact (relabel_mem names t "vbmm" (f.val * 128)).trans (words f.val f.isLt)

#axiomsClean first_product
#axiomsClean concrete
#axiomsClean source
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceOuter
