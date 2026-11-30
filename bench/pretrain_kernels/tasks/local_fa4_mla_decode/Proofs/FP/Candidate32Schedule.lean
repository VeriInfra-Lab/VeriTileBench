import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate32Flow

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame GroupFrame first_cell_after_grouped frame_after_grouped)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 13000000

attribute [local irreducible] prepareCandidate32 in
theorem execute_candidate32_grouped (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b candidate32.surfaceBody s t ∧ MatrixFrame "candidate_vbmm_4" s t := by
  let start := prepareCandidate32 rest 256 64 s
  have init : Trace (model rest) b (startCandidate32 256 64) s start.val :=
    ⟨start.property,safePrepareCandidate32 rest 256 64 s b⟩
  have mem : start.val.mem=s.mem := by unfold start prepareCandidate32; rfl
  have frame : MatrixFrame "candidate_vbmm_4" s start.val := fun r x _ => congrFun (congrFun mem r) x
  have each (g : Nat) (u : State Word) (inside : g<8) (axes : AxesCandidate32 256 64 u) :
      ∃ t, Trace (model rest) b (bodyCandidate32 256 64) (u.setReg "r32_group" .nat [] (fun _=>g)) t ∧ AxesCandidate32 256 64 t ∧
        MatrixFrame "candidate_vbmm_4" u t := by
    obtain ⟨t,ran⟩ := candidate_dot_step32 rest b 256 64 u g axes (by decide) inside
      (fit "candidate_vto_copy_10" 512 (by decide))
      (fit "candidate_vto_copy_11" 16384 (by decide))
      (fit "candidate_vbmm_4" 2048 (by decide))
    exact ⟨t,ran.trace,ran.axes,fun r x other=>ran.frame r x (Or.inl other)⟩
  obtain ⟨t,tail,kept⟩ := frame_after_grouped (model rest) b "r32_group" 8
    (bodyCandidate32 256 64) "candidate_vbmm_4" (AxesCandidate32 256 64) s start.val (preparedCandidate32 rest 256 64 s) frame each
  refine ⟨t,?_,kept⟩
  rw [←widthCandidate32_exact,splitCandidate32]
  exact init.concat tail

#axiomsClean execute_candidate32_grouped
end
end VeriTile.Triton.FP.FA4MLA.Decode
