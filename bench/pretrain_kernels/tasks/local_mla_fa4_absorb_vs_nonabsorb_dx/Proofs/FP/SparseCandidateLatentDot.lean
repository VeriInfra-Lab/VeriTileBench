import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseJoinedValueWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateHeadGradientWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.FirstNaNDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseCandidateLatentDot

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf read_bf indexed_loop nan16 arithmetic model witnessRest dot_zero_literal)
open VeriTile.Triton.FP.FA4MLA (nan32 foldl_fixed foldl_words)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_triton_router_cast.SourceGraph.Graph (values scalar)
open local_mla_fa4_te_rope_absorb_fwd.OverflowRow (add_left_nan)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_dx
open CandidateHeadGradientTile
open CandidateScores (backend)
open CandidateHeadGradientWords (Coefficients)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 8000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] local_triton_router_cast.SourceGraph.Graph.values

private abbrev machine (rest : Algebra Word) := witnessRest (withKeyWidth (CandidateScores.argument rest))
private abbrev limits := local_mla_fa4_absorb_vs_nonabsorb_dx.BufferBounds.bounds
private abbrev leftWords (s : State Word) :=
  MemoryAs s "candidate_vcat_9" 262144 (fun i => bf (SparseCandidateJoined.valueWord i))

def resultWord (row : Nat) := if row < 2 then nan16 else plus16

private def index (row lane : Nat) :=
  let i := row * 1024 + lane
  i / 1024 % 256 * 1024 + i % 8 * 128 + i / 8 % 128

private def weightIndex (lane col : Nat) :=
  let i := lane * 512 + col
  i / 512 % 8 * 131072 + i / 4096 % 128 * 512 + col % 512 + 65536

private theorem index_fit (row lane : Nat) : index row lane < 262144 := by
  dsimp only [index]; omega

private theorem weight_zero (s : State Word) (weights : Coefficients s) (lane col : Nat) :
    s.mem "candidate_vto_copy_5" (weightIndex lane col) = bf plus16 := by
  have fit : weightIndex lane col < 1048576 := by dsimp only [weightIndex]; omega
  have blank (head pos c : Nat) (hp : pos < 128) (hc : c < 512) :
      (head * 131072 + pos * 512 + c + 65536) / 512 % 256 ≠ 0 := by omega
  have inactive : ¬ ((weightIndex lane col) / 512 % 256 = 0 ∧ (weightIndex lane col) % 512 = 0) := by
    intro h
    exact blank _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h.1
  simpa only [if_neg inactive] using weights _ fit

theorem first_nan {m n k : Nat} (rest : Algebra Word)
    (lhs : Values Word .bf16 [m,k+1]) (rhs : Values Word .bf16 [k+1,n]) (i : TileIndex [m,n])
    (bad : FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (lhs (i.1,0,PUnit.unit)).bf)
      (FP.cast .fp32 .ieeeValue (rhs (0,i.2.1,PUnit.unit)).bf) = nan32) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] lhs rhs i)) = bf nan16 := by
  rcases i with ⟨row,col,⟨⟩⟩
  let p (j : Fin (k+1)) := FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (lhs (row,j,PUnit.unit)).bf)
    (FP.cast .fp32 .ieeeValue (rhs (j,col,PUnit.unit)).bf)
  have first : p 0 = nan32 := bad
  have total : (List.finRange (k+1)).foldl (fun acc j => FP.add .ieeeValue acc (p j)) zero32 = nan32 := by
    rw [List.finRange_succ, List.foldl_cons, first, show FP.add .ieeeValue zero32 nan32 = nan32 by decide +kernel]
    exact foldl_fixed _ _ _ (fun j _ => add_left_nan _)
  have out : values (scalar (arithmetic rest)) .bf16 .bf16 [] lhs rhs (row,col,PUnit.unit) = store32 nan32 := by
    simp only [values, dot_zero_literal]
    exact (foldl_words (List.finRange (k+1)) p zero32).trans (congrArg store32 total)
  rw [out]
  rfl

private def location {rows cols : Nat} (g : Nat) (i : TileIndex [rows,cols]) :=
  g * 131072 + i.1.val * 512 + i.2.1.val

private theorem at_word (rest : Algebra Word) (rows cols g : Nat) (s : State Word) (axes : Axes rows cols .value s)
    (rowsFit : rows ≤ 256) (colsFit : cols ≤ 512)
    (left : leftWords s) (weights : Coefficients s) (i : TileIndex [rows,cols]) :
    (group_run rest rows cols .value s g axes).val.mem "candidate_vbmm_21" (location g i) =
      bf (resultWord i.1.val) := by
  have injective : Function.Injective (@location rows cols g) := by
    intro x y same
    unfold location at same
    have hx := x.2.1.isLt.trans_le colsFit
    have hy := y.2.1.isLt.trans_le colsFit
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))
  simp only [group_run]
  erw [State.scatter_readback "candidate_vbmm_21" (location g) _ _ i injective]
  try dsimp only
  by_cases early : i.1.val < 2
  · rw [resultWord, if_pos early]
    apply first_nan (machine rest)
    change FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vcat_9" (index i.1.val 0)).read .bf16).bf)
      (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vto_copy_5" (weightIndex 0 i.2.1.val)).read .bf16).bf) = nan32
    rw [left _ (index_fit _ _), weight_zero s weights, read_bf, read_bf, SparseJoinedValueWords.joined_cell _ (index_fit _ _)]
    have active : index i.1.val 0 = 0 ∨ index i.1.val 0 = 1024 := by
      have options : i.1.val = 0 ∨ i.1.val = 1 := by omega
      rcases options with h | h <;> rw [h] <;> decide +kernel
    rw [SparseJoinedValueWords.cell, if_pos active]
    decide +kernel
  · rw [resultWord, if_neg early]
    apply local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot.bf16 (machine rest) (by decide)
    intro lane
    change FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vcat_9" (index i.1.val lane.val)).read .bf16).bf)
      (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vto_copy_5" (weightIndex lane.val i.2.1.val)).read .bf16).bf) = zero32
    rw [left _ (index_fit _ _), weight_zero s weights, read_bf, read_bf, SparseJoinedValueWords.joined_cell _ (index_fit _ _)]
    have rowBound := i.1.isLt.trans_le rowsFit
    have laneBound := lane.isLt
    have row : (i.1.val*1024+lane.val)/1024%256 = i.1.val := by omega
    have neither : ¬ (index i.1.val lane.val = 0 ∨ index i.1.val lane.val = 1024) := by
      dsimp only [index]; rw [row]; omega
    rw [SparseJoinedValueWords.cell,if_neg neither]
    split <;> decide +kernel

private abbrev output (s : State Word) :=
  MemoryAs s "candidate_vbmm_21" 131072 (fun i => bf (resultWord (i / 512)))

private theorem readback (rest : Algebra Word) (s : State Word) (axes : Axes 256 512 .value s)
    (left : leftWords s) (weights : Coefficients s) : output (group_run rest 256 512 .value s 0 axes).val := by
  intro i live
  let row : Fin 256 := ⟨i / 512, by omega⟩
  let col : Fin 512 := ⟨i % 512, Nat.mod_lt _ (by decide)⟩
  have here := at_word rest 256 512 0 s axes (Nat.le_refl _) (Nat.le_refl _) left weights (row,col,PUnit.unit)
  have eq : row.val*512+col.val = i := by dsimp [row,col]; omega
  simpa only [location, Nat.zero_mul, Nat.zero_add,eq] using here

private def progress (g : Nat) (s : State Word) : Prop :=
  if g = 0 then Axes 256 512 .value s ∧ leftWords s ∧ Coefficients s else output s

attribute [local irreducible] prepare group_run in
theorem execute (rest : Algebra Word) (s : State Word) (left : leftWords s) (weights : Coefficients s) :
    ∃ t, Trace (backend rest) limits ((local_mla_fa4_absorb_vs_nonabsorb_dx.Kernels.candidate.surfaceBody.drop 697).take 4)
      s t ∧ output t := by
  let a := prepare rest 256 512 .value s
  have front : Trace (backend rest) limits (axesCode 256 512 .value) s a.val := ⟨a.property, prepare_safe rest 256 512 .value s limits⟩
  have mem : a.val.mem = s.mem := by unfold a prepare; rfl
  have start : progress 0 a.val :=
    ⟨axes_ready rest 256 512 .value s, fun i hi => (congrFun (congrFun mem _) i).trans (left i hi),
      fun i hi => (congrFun (congrFun mem _) i).trans (weights i hi)⟩
  have advance (g : Nat) (p : State Word) (live : g < 1) (before : progress g p) :
      ∃ t, Trace (backend rest) limits (groupCode 256 512 .value) (p.setReg (groupName .value) .nat [] (fun _ => g)) t ∧ progress (g+1) t := by
    have eq : g = 0 := by omega
    subst g
    rcases before with ⟨axes,lhs,rhs⟩
    let t := group_run rest 256 512 .value p 0 axes
    have ran : Trace (backend rest) limits (groupCode 256 512 .value) (p.setReg (groupName .value) .nat [] (fun _ => 0)) t.val :=
      ⟨t.property, group_safe rest 256 512 .value p 0 axes limits (Nat.le_refl _) (Nat.le_refl _) rfl
        (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
    exact ⟨t.val, ran, readback rest p axes lhs rhs⟩
  obtain ⟨t, tail, result⟩ := indexed_loop (backend rest) limits (groupName .value) 1 (groupCode 256 512 .value)
    progress a.val start advance
  have layout : axesCode 256 512 .value ++ [.forRangeDyn (groupName .value) (.constNat 0) (.constNat 1) (.constNat 1)
      (groupCode 256 512 .value)] = (local_mla_fa4_absorb_vs_nonabsorb_dx.Kernels.candidate.surfaceBody.drop 697).take 4 := rfl
  exact ⟨t, pin (front.concat tail) layout, result⟩

#axiomsClean first_nan
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseCandidateLatentDot
