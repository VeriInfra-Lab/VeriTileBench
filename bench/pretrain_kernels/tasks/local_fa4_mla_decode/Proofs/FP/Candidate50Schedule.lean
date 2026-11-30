import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate50Flow

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame GroupFrame first_cell_after_grouped frame_after_grouped)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 13000000

attribute [local irreducible] prepareCandidate50 in
theorem execute_candidate50_grouped (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b candidate50.surfaceBody s t ∧ MatrixFrame "candidate_vbmm_7" s t := by
  let start := prepareCandidate50 rest 256 512 s
  have init : Trace (model rest) b (startCandidate50 256 512) s start.val :=
    ⟨start.property,safePrepareCandidate50 rest 256 512 s b⟩
  have mem : start.val.mem=s.mem := by unfold start prepareCandidate50; rfl
  have frame : MatrixFrame "candidate_vbmm_7" s start.val := fun r x _ => congrFun (congrFun mem r) x
  have each (g : Nat) (u : State Word) (inside : g<8) (axes : AxesCandidate50 256 512 u) :
      ∃ t, Trace (model rest) b (bodyCandidate50 256 512) (u.setReg "r50_group" .nat [] (fun _=>g)) t ∧ AxesCandidate50 256 512 t ∧
        MatrixFrame "candidate_vbmm_7" u t := by
    obtain ⟨t,ran⟩ := candidate_dot_step50 rest b 256 512 u g axes (by decide) inside
      (fit "candidate_vto_copy_17" 4096 (by decide))
      (fit "candidate_vto_copy_18" 131072 (by decide))
      (fit "candidate_vbmm_7" 2048 (by decide))
    exact ⟨t,ran.trace,ran.axes,fun r x other=>ran.frame r x (Or.inl other)⟩
  obtain ⟨t,tail,kept⟩ := frame_after_grouped (model rest) b "r50_group" 8
    (bodyCandidate50 256 512) "candidate_vbmm_7" (AxesCandidate50 256 512) s start.val (preparedCandidate50 rest 256 512 s) frame each
  refine ⟨t,?_,kept⟩
  rw [←widthCandidate50_exact,splitCandidate50]
  exact init.concat tail

#axiomsClean execute_candidate50_grouped
end
end VeriTile.Triton.FP.FA4MLA.Decode
