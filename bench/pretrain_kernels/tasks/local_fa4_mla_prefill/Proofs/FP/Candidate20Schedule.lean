import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate20Flow
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.ValueDotWords

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
attribute [local irreducible] List.finRange TileShape.allIndices


attribute [local irreducible] prepareCandidate20 in
theorem execute_candidate20_grouped (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b candidate20.surfaceBody s t ∧ MatrixFrame "candidate_vbmm_3" s t := by
  let a := prepareCandidate20 rest (128) (128) (512) s
  have init : Trace (model rest) b (startCandidate20 (128) (128) (512)) s a.val :=
    ⟨a.property,safePrepareCandidate20 rest (128) (128) (512) s b⟩
  have mem : a.val.mem=s.mem := by unfold a prepareCandidate20; rfl
  have frame : MatrixFrame "candidate_vbmm_3" s a.val := fun r i _ => congrFun (congrFun mem r) i
  have each (g : Nat) (u : State Word) (inside : g<8) (axes : AxesCandidate20 128 128 512 u) :
      ∃ t, Trace (model rest) b (bodyCandidate20 (128) (128) (512)) (u.setReg "r20_group" .nat [] (fun _=>g)) t
        ∧ AxesCandidate20 128 128 512 t ∧ MatrixFrame "candidate_vbmm_3" u t := by
    obtain ⟨t,ran⟩ := candidate_dot_step20 rest b (128) (128) (512) u g axes (by decide) (by decide) inside
      (fit "candidate_vto_copy_7" 524288 (by decide))
      (fit "candidate_vto_copy_8" 65536 (by decide))
      (fit "candidate_vbmm_3" 131072 (by decide))
    exact ⟨t,ran.trace,ran.axes,fun r i other=>ran.frame r i (Or.inl other)⟩
  obtain ⟨t,tail,done⟩ := frame_after_grouped (model rest) b "r20_group" 8
    (bodyCandidate20 (128) (128) (512)) "candidate_vbmm_3" (AxesCandidate20 128 128 512)
    s a.val (preparedCandidate20 rest (128) (128) (512) s) frame each
  refine ⟨t,?_,done⟩
  rw [←widthCandidate20_exact,splitCandidate20]
  exact init.concat tail

#axiomsClean execute_candidate20_grouped
end
end VeriTile.Triton.FP.FA4MLA.Prefill
