import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate5Flow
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

def CandidateQueryZeros (s : State Word) : Prop :=
  ∀ j, j < 524288 → s.mem "candidate_vto_copy_2" j=f32Cell zero32

def CandidateKeyZeros (s : State Word) : Prop :=
  ∀ j, j < 65536 → s.mem "candidate_vto_copy_3" j=f32Cell zero32

theorem first_candidate_value_score_dot (rest : Algebra Word) (s : State Word)
    (query : CandidateQueryZeros s) (key : CandidateKeyZeros s) :
    dotCell5 rest (queryMatrix5 (lanes:=512) s 0) (keyMatrix5 (lanes:=512) s 0)
      ((0:Fin 128),(0:Fin 128),PUnit.unit) = f32Cell zero32 := by
  have left' (j : Fin 512) :
      (queryMatrix5 (lanes:=512) s 0 ((0:Fin 128),j,PUnit.unit)).f32=zero32 ∨
        (queryMatrix5 (lanes:=512) s 0 ((0:Fin 128),j,PUnit.unit)).f32=largest32 := by
    left
    unfold queryMatrix5
    rw [query _ (addressLeft5_bounded _ _)]
    rfl
  have right' (j : Fin 512) :
      (keyMatrix5 (lanes:=512) s 0 (j,(0:Fin 128),PUnit.unit)).f32=zero32 := by
    unfold keyMatrix5
    rw [key _ (addressRight5_bounded _ _)]
    rfl
  unfold dotCell5
  rw [ordered_dot_fp32,zero_fp32_dot _ _ _ _ left' right']
  rfl

attribute [local irreducible] prepareCandidate5 in
theorem execute_candidate5_grouped (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word) (query : CandidateQueryZeros s) (key : CandidateKeyZeros s) :
    ∃ t, Trace (model rest) b candidate5.surfaceBody s t ∧ MatrixFrame "candidate_vbmm_1" s t ∧ t.mem "candidate_vbmm_1" 0=f32Cell zero32 := by
  let a := prepareCandidate5 rest (128) (128) (512) s
  have init : Trace (model rest) b (startCandidate5 (128) (128) (512)) s a.val :=
    ⟨a.property,safePrepareCandidate5 rest (128) (128) (512) s b⟩
  have mem : a.val.mem=s.mem := by unfold a prepareCandidate5; rfl
  have frame : MatrixFrame "candidate_vbmm_1" s a.val := fun r i _ => congrFun (congrFun mem r) i
  have each (g : Nat) (u : State Word) (inside : g<8) (axes : AxesCandidate5 128 128 512 u) :
      ∃ t, Trace (model rest) b (bodyCandidate5 (128) (128) (512)) (u.setReg "r5_group" .nat [] (fun _=>g)) t
        ∧ AxesCandidate5 128 128 512 t ∧ GroupFrame "candidate_vbmm_1" 16384 g u t ∧
          (g=0 → MatrixFrame "candidate_vbmm_1" s u → t.mem "candidate_vbmm_1" 0=f32Cell zero32) := by
    obtain ⟨t,ran⟩ := candidate_dot_step5 rest b (128) (128) (512) u g axes (by decide) (by decide) inside
      (fit "candidate_vto_copy_2" 524288 (by decide))
      (fit "candidate_vto_copy_3" 65536 (by decide))
      (fit "candidate_vbmm_1" 131072 (by decide))
    refine ⟨t,ran.trace,ran.axes,ran.frame,?_⟩
    intro first prior
    subst g
    have seen := ran.output ((0:Fin 128),(0:Fin 128),PUnit.unit)
    simp only [dotAddress5,Fin.val_zero,Nat.zero_mul,Nat.zero_add] at seen
    have q : CandidateQueryZeros u := by intro j inside; rw [prior "candidate_vto_copy_2" j (by decide)]; exact query j inside
    have k : CandidateKeyZeros u := by intro j inside; rw [prior "candidate_vto_copy_3" j (by decide)]; exact key j inside
    exact seen.trans (first_candidate_value_score_dot rest u q k)
  obtain ⟨t,tail,done,observed⟩ := first_cell_after_grouped (model rest) b "r5_group" 8 16384
    (by decide) (by decide) (bodyCandidate5 (128) (128) (512)) "candidate_vbmm_1" (f32Cell zero32) (AxesCandidate5 128 128 512)
    s a.val (preparedCandidate5 rest (128) (128) (512) s) frame each
  refine ⟨t,?_,done,observed⟩
  rw [←widthCandidate5_exact,splitCandidate5]
  exact init.concat tail

#axiomsClean first_candidate_value_score_dot
#axiomsClean execute_candidate5_grouped
end
end VeriTile.Triton.FP.FA4MLA.Prefill
