import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate2Flow
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.ScoreProducts

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame GroupFrame first_cell_after_grouped frame_after_grouped)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 13000000

attribute [local irreducible] prepareCandidate2 in
theorem execute_candidate2_grouped (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word) (query : CandidateQuery s) (key : CandidateKey s) :
    ∃ t, Trace (model rest) b candidate2.surfaceBody s t ∧ MatrixFrame "candidate_vbmm" s t ∧ (∀ j : Fin 256, t.mem "candidate_vbmm" j.val=f32Cell midpoint) := by
  let start := prepareCandidate2 rest 256 64 s
  have init : Trace (model rest) b (startCandidate2 256 64) s start.val :=
    ⟨start.property,safePrepareCandidate2 rest 256 64 s b⟩
  have mem : start.val.mem=s.mem := by unfold start prepareCandidate2; rfl
  have frame : MatrixFrame "candidate_vbmm" s start.val := fun r x _ => congrFun (congrFun mem r) x
  have each (g : Nat) (u : State Word) (inside : g<8) (axes : AxesCandidate2 256 64 u) :
      ∃ t, Trace (model rest) b (bodyCandidate2 256 64) (u.setReg "r2_group" .nat [] (fun _=>g)) t ∧ AxesCandidate2 256 64 t ∧
        GroupFrame "candidate_vbmm" 256 g u t ∧ (g=0 → MatrixFrame "candidate_vbmm" s u → (∀ j : Fin 256, t.mem "candidate_vbmm" j.val=f32Cell midpoint)) := by
    obtain ⟨t,ran⟩ := candidate_dot_step2 rest b 256 64 u g axes (by decide) inside
      (fit "candidate_vto_copy" 512 (by decide))
      (fit "candidate_vto_copy_1" 16384 (by decide))
      (fit "candidate_vbmm" 2048 (by decide))
    refine ⟨t,ran.trace,ran.axes,ran.frame,?_⟩
    intro first prior j
    subst g
    have seen := ran.output ((0:Fin 1),j,PUnit.unit)
    simp only [dotAddress2,Nat.zero_mul,Nat.zero_add,Fin.val_zero] at seen
    have q : CandidateQuery u := by intro i; rw [prior "candidate_vto_copy" i.val (by decide)]; exact query i
    have k : CandidateKey u := by intro j i; rw [prior "candidate_vto_copy_1" (j.val*64+i.val) (by decide)]; exact key j i
    exact seen.trans (candidate_score_row rest u q k j)
  obtain ⟨t,tail,kept,seen⟩ := first_row_after_grouped (model rest) b "r2_group" 8 256
    (by decide) 256 (by decide) (bodyCandidate2 256 64) "candidate_vbmm" (f32Cell midpoint) (AxesCandidate2 256 64)
    s start.val (preparedCandidate2 rest 256 64 s) frame each
  refine ⟨t,?_,kept,seen⟩
  rw [←widthCandidate2_exact,splitCandidate2]
  exact init.concat tail

#axiomsClean execute_candidate2_grouped
end
end VeriTile.Triton.FP.FA4MLA.Decode
