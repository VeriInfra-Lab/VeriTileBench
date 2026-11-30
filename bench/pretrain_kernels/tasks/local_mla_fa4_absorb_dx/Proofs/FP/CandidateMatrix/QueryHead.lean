import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateMatrix.QueryHeadTrace
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.FlatMatrixLoad
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.GradientModel
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ZeroDot
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateMatrix.QueryHead

open VeriTile Triton FP.Structural
open local_mla_fa4_hd256_absorb_dx
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs sixteen16 queryWord bf read_bf supported16 supported32 supportedUntyped canonical_fp32_load)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot (bf16)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate)
open local_mla_fa4_hd256_absorb_dx.GradientModel (withLiterals)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 9200000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

private abbrev leftOffset (a b : Nat) := leftPlan.position.evaluate (a * 1536 + b)
private def rightOffset (a b : Nat) := (a % 1536) * 256 + b % 256

private theorem left_fits (a b : Nat) : leftOffset a b < 393216 :=
  left_address (a * 1536 + b)

private theorem right_fits (a b : Nat) : rightOffset a b < 393216 := by
  unfold rightOffset
  omega

private theorem products_zero (s : State Word) (row col lane : Nat)
    (left : MemoryAs s "candidate_vcat_11" 393216 (fun _ => bf plus16))
    (right : MemoryAs s "candidate_vto_copy_2" 393216 (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16))) :
    FP.mul .ieeeValue
      (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vcat_11" (leftOffset row lane)).read .bf16).bf)
      (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vto_copy_2" (rightOffset lane col)).read .bf16).bf) = zero32 := by
  rw [left _ (left_fits _ _), right _ (right_fits _ _), read_bf, read_bf]
  split <;> decide +kernel

set_option maxHeartbeats 2300000 in
private theorem word (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : Axes rows cols s) (colsFit : cols ≤ 256) (i : TileIndex [rows, cols])
    (left : MemoryAs s "candidate_vcat_11" 393216 (fun _ => bf plus16))
    (right : MemoryAs s "candidate_vto_copy_2" 393216 (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16))) :
    (evaluate rest rows cols s axes).val.mem "candidate_vmm_10" (address i) = bf plus16 := by
  simp only [evaluate, finish]
  refine (State.scatter_readback "candidate_vmm_10" (@address rows cols) _ _ i
    (injective rows cols colsFit)).trans ?_
  try dsimp only
  let lhs : Values Word .bf16 [rows, 1536] := FlatMatrixLoad.words leftPlan rows 1536 s
  let rhs : Values Word .bf16 [1536, cols] :=
    fun j => ((afterLoad rows s).mem "candidate_vto_copy_2" (rightOffset j.1.val j.2.1.val)).read .bf16
  have terms (lane : Fin 1536) :
      FP.mul .ieeeValue
        (FP.cast .fp32 .ieeeValue (lhs (i.1, lane, PUnit.unit)).bf)
        (FP.cast .fp32 .ieeeValue (rhs (lane, i.2.1, PUnit.unit)).bf) = zero32 := by
    dsimp only [lhs, rhs]
    rw [FlatMatrixLoad.read_cell]
    exact products_zero s i.1.val i.2.1.val lane.val left right
  let engine := local_mla_fa4_absorb_sink_fwd.Model.primitive
    (withBf16Sums (withLog (withBf16Add (withBf16Negate (withLiterals rest)))))
  let observed := bf16 engine (show 0 < 1536 by decide) lhs rhs i terms
  exact observed

attribute [local irreducible] evaluate prepare Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : MemoryAs s "candidate_vcat_11" 393216 (fun _ => bf plus16))
    (right : MemoryAs s "candidate_vto_copy_2" 393216
      (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16))) :
    ∃ t, Trace (machine rest) caps ((Kernels.candidate.surfaceBody.drop 895).take 8) s t ∧
      MemoryAs t "candidate_vmm_10" 65536 (fun _ => bf plus16) := by
  let a := prepare rest 256 256 s
  let axes := prepared rest 256 256 s
  let t := evaluate rest 256 256 a.val axes
  have addresses : Trace (machine rest) caps (axesCode 256 256) s a.val :=
    ⟨a.property, prepare_safe rest 256 256 s⟩
  have dot : Trace (machine rest) caps (matCode 256 256) a.val t.val :=
    ⟨t.property, safe rest 256 256 a.val axes (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have checked : Trace (machine rest) caps (code 256 256).surfaceBody s t.val :=
    List.take_append_drop 3 (code 256 256).surfaceBody ▸ addresses.concat dot
  have same : a.val.mem = s.mem := by unfold a prepare; rfl
  have left' : MemoryAs a.val "candidate_vcat_11" 393216 (fun _ => bf plus16) :=
    fun i hi => (congrFun (congrFun same "candidate_vcat_11") i).trans (left i hi)
  have right' : MemoryAs a.val "candidate_vto_copy_2" 393216
      (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16)) :=
    fun i hi => (congrFun (congrFun same "candidate_vto_copy_2") i).trans (right i hi)
  refine ⟨t.val, pin checked source, ?_⟩
  intro i live
  let cell := FP.DenseTile.matrixIndex 256 256 i live
  have offset : address cell = i := by
    simpa only [address, cell, TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero, Nat.zero_add]
      using FP.DenseTile.matrixIndex_offset 256 256 i live
  have observed := word rest 256 256 a.val axes (Nat.le_refl _) cell left' right'
  rw [offset] at observed
  exact observed

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateMatrix.QueryHead
