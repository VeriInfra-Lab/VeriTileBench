import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Row
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.TypedInput
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.PretrainKernels.te_fused_attn_mla.FPWitness (bounds)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 13000000

/-- Transfer a typed store fact to the next stage's typed load. -/
theorem readCell {d : TileDType} {cell : Cell Carrier} {v : FP.Structural.Value Carrier d}
    (stored : cell=Cell.mk d v) : cell.read d=v := by
  subst cell
  simp [Cell.read]

attribute [local irreducible] softmaxRun ComputeKernel.surfaceBody
theorem softmax_stage (candidate : Bool) (rest : Algebra Carrier) (source : ComputeKernel)
    (src dst : RegionName) (n : Nat) (extent : 128 ≤ n)
    (code : source.surfaceBody=(softmaxWidth src dst n).surfaceBody)
    (input : 131072 ≤ bounds src) (output : n ≤ bounds dst) (s : State Carrier)
    (scores : ∀ j : Fin 128, (s.mem src j.val).read .real=value32 (rowWord candidate j.val)) :
    ∃ t, Trace (selected rest) bounds source.surfaceBody s t ∧
      (∀ j : Fin 128, (t.mem dst j.val).read .real=value32 (probability candidate j.val)) ∧
      (∀ r i, r≠dst → t.mem r i=s.mem r i) := by
  let t := softmaxRun src dst n (selected rest) s
  rw [code]
  refine ⟨t.val,⟨t.property,softmax_safe src dst n (selected rest) s bounds input output⟩,?_,?_⟩
  · intro j
    let ix : Fin n := ⟨j.val,j.isLt.trans_le extent⟩
    exact readCell (softmax_first_row candidate rest src dst n s ix j.isLt scores)
  · intro r i ne
    exact softmax_frame src dst n (selected rest) s r i (Or.inl ne)

#axiomsClean softmax_stage
end
end VeriTile.Triton.FP.TEMlaPair.Forward
