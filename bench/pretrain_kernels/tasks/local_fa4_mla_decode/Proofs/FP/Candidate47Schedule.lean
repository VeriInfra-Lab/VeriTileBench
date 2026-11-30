import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate47Flow

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame GroupFrame first_cell_after_grouped frame_after_grouped)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 13000000

attribute [local irreducible] prepareCandidate47 in
theorem execute_candidate47_grouped (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b candidate47.surfaceBody s t ∧ MatrixFrame "candidate_vbmm_6" s t := by
  let start := prepareCandidate47 rest 256 64 s
  have init : Trace (model rest) b (startCandidate47 256 64) s start.val :=
    ⟨start.property,safePrepareCandidate47 rest 256 64 s b⟩
  have mem : start.val.mem=s.mem := by unfold start prepareCandidate47; rfl
  have frame : MatrixFrame "candidate_vbmm_6" s start.val := fun r x _ => congrFun (congrFun mem r) x
  have each (g : Nat) (u : State Word) (inside : g<8) (axes : AxesCandidate47 256 64 u) :
      ∃ t, Trace (model rest) b (bodyCandidate47 256 64) (u.setReg "r47_group" .nat [] (fun _=>g)) t ∧ AxesCandidate47 256 64 t ∧
        MatrixFrame "candidate_vbmm_6" u t := by
    obtain ⟨t,ran⟩ := candidate_dot_step47 rest b 256 64 u g axes (by decide) inside
      (fit "candidate_vto_copy_15" 512 (by decide))
      (fit "candidate_vto_copy_16" 16384 (by decide))
      (fit "candidate_vbmm_6" 2048 (by decide))
    exact ⟨t,ran.trace,ran.axes,fun r x other=>ran.frame r x (Or.inl other)⟩
  obtain ⟨t,tail,kept⟩ := frame_after_grouped (model rest) b "r47_group" 8
    (bodyCandidate47 256 64) "candidate_vbmm_6" (AxesCandidate47 256 64) s start.val (preparedCandidate47 rest 256 64 s) frame each
  refine ⟨t,?_,kept⟩
  rw [←widthCandidate47_exact,splitCandidate47]
  exact init.concat tail

#axiomsClean execute_candidate47_grouped
end
end VeriTile.Triton.FP.FA4MLA.Decode
