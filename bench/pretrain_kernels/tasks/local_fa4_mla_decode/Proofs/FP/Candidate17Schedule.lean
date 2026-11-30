import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate17Flow

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame GroupFrame first_cell_after_grouped frame_after_grouped)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 13000000

attribute [local irreducible] prepareCandidate17 in
theorem execute_candidate17_grouped (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b candidate17.surfaceBody s t ∧ MatrixFrame "candidate_vbmm_2" s t := by
  let start := prepareCandidate17 rest 256 64 s
  have init : Trace (model rest) b (startCandidate17 256 64) s start.val :=
    ⟨start.property,safePrepareCandidate17 rest 256 64 s b⟩
  have mem : start.val.mem=s.mem := by unfold start prepareCandidate17; rfl
  have frame : MatrixFrame "candidate_vbmm_2" s start.val := fun r x _ => congrFun (congrFun mem r) x
  have each (g : Nat) (u : State Word) (inside : g<8) (axes : AxesCandidate17 256 64 u) :
      ∃ t, Trace (model rest) b (bodyCandidate17 256 64) (u.setReg "r17_group" .nat [] (fun _=>g)) t ∧ AxesCandidate17 256 64 t ∧
        MatrixFrame "candidate_vbmm_2" u t := by
    obtain ⟨t,ran⟩ := candidate_dot_step17 rest b 256 64 u g axes (by decide) inside
      (fit "candidate_vto_copy_5" 512 (by decide))
      (fit "candidate_vto_copy_6" 16384 (by decide))
      (fit "candidate_vbmm_2" 2048 (by decide))
    exact ⟨t,ran.trace,ran.axes,fun r x other=>ran.frame r x (Or.inl other)⟩
  obtain ⟨t,tail,kept⟩ := frame_after_grouped (model rest) b "r17_group" 8
    (bodyCandidate17 256 64) "candidate_vbmm_2" (AxesCandidate17 256 64) s start.val (preparedCandidate17 rest 256 64 s) frame each
  refine ⟨t,?_,kept⟩
  rw [←widthCandidate17_exact,splitCandidate17]
  exact init.concat tail

#axiomsClean execute_candidate17_grouped
end
end VeriTile.Triton.FP.FA4MLA.Decode
