import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate17Flow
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


attribute [local irreducible] prepareCandidate17 in
theorem execute_candidate17_grouped (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b candidate17.surfaceBody s t ∧ MatrixFrame "candidate_vbmm_2" s t := by
  let a := prepareCandidate17 rest (128) (128) (64) s
  have init : Trace (model rest) b (startCandidate17 (128) (128) (64)) s a.val :=
    ⟨a.property,safePrepareCandidate17 rest (128) (128) (64) s b⟩
  have mem : a.val.mem=s.mem := by unfold a prepareCandidate17; rfl
  have frame : MatrixFrame "candidate_vbmm_2" s a.val := fun r i _ => congrFun (congrFun mem r) i
  have each (g : Nat) (u : State Word) (inside : g<8) (axes : AxesCandidate17 128 128 64 u) :
      ∃ t, Trace (model rest) b (bodyCandidate17 (128) (128) (64)) (u.setReg "r17_group" .nat [] (fun _=>g)) t
        ∧ AxesCandidate17 128 128 64 t ∧ MatrixFrame "candidate_vbmm_2" u t := by
    obtain ⟨t,ran⟩ := candidate_dot_step17 rest b (128) (128) (64) u g axes (by decide) (by decide) inside
      (fit "candidate_vto_copy_5" 65536 (by decide))
      (fit "candidate_vto_copy_6" 8192 (by decide))
      (fit "candidate_vbmm_2" 131072 (by decide))
    exact ⟨t,ran.trace,ran.axes,fun r i other=>ran.frame r i (Or.inl other)⟩
  obtain ⟨t,tail,done⟩ := frame_after_grouped (model rest) b "r17_group" 8
    (bodyCandidate17 (128) (128) (64)) "candidate_vbmm_2" (AxesCandidate17 128 128 64)
    s a.val (preparedCandidate17 rest (128) (128) (64) s) frame each
  refine ⟨t,?_,done⟩
  rw [←widthCandidate17_exact,splitCandidate17]
  exact init.concat tail

#axiomsClean execute_candidate17_grouped
end
end VeriTile.Triton.FP.FA4MLA.Prefill
