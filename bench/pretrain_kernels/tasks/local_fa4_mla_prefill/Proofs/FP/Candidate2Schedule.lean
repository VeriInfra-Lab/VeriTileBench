import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate2Flow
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

def CandidateQueryPrefix (s : State Word) : Prop :=
  ∀ j : Fin 64, s.mem "candidate_vto_copy" j.val=f32Cell (FP.cast .fp32 .ieeeValue (finiteWord (j.val=0)))

def CandidateKeyZero (s : State Word) : Prop :=
  ∀ j : Fin 64, s.mem "candidate_vto_copy_1" j.val=f32Cell zero32

theorem first_candidate_score_dot (rest : Algebra Word) (s : State Word)
    (query : CandidateQueryPrefix s) (key : CandidateKeyZero s) :
    dotCell2 rest (queryMatrix2 (lanes:=64) s 0) (keyMatrix2 (lanes:=64) s 0)
      ((0:Fin 128),(0:Fin 128),PUnit.unit) = f32Cell zero32 := by
  have left' (j : Fin 64) :
      (queryMatrix2 (lanes:=64) s 0 ((0:Fin 128),j,PUnit.unit)).f32=zero32 ∨
        (queryMatrix2 (lanes:=64) s 0 ((0:Fin 128),j,PUnit.unit)).f32=largest32 := by
    have hj := j.isLt
    have addr : addressLeft2 0 ((0:Fin 128),j,PUnit.unit)=j.val := by
      unfold addressLeft2
      dsimp only
      simp only [Fin.val_zero,Nat.zero_mod,Nat.zero_mul,Nat.zero_add]
      omega
    unfold queryMatrix2
    rw [addr, query j]
    change FP.cast .fp32 .ieeeValue (finiteWord (j.val=0)) = zero32 ∨
      FP.cast .fp32 .ieeeValue (finiteWord (j.val=0)) = largest32
    by_cases first : j.val=0
    · exact Or.inr (by simp only [finiteWord,first,if_true,largest32])
    · exact Or.inl (by
        simp only [finiteWord,first,if_false]
        decide +kernel)
  have right' (j : Fin 64) :
      (keyMatrix2 s 0 (j,(0:Fin 128),PUnit.unit)).f32=zero32 := by
    have hj := j.isLt
    have addr : addressRight2 0 (j,(0:Fin 128),PUnit.unit)=j.val := by
      unfold addressRight2
      dsimp only
      simp only [Fin.val_zero,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
      omega
    unfold keyMatrix2
    rw [addr,key j]
    rfl
  unfold dotCell2
  rw [ordered_dot_fp32,zero_fp32_dot _ _ _ _ left' right']
  rfl

attribute [local irreducible] prepareCandidate2 in
theorem execute_candidate2_grouped (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word) (query : CandidateQueryPrefix s) (key : CandidateKeyZero s) :
    ∃ t, Trace (model rest) b candidate2.surfaceBody s t ∧ MatrixFrame "candidate_vbmm" s t ∧ t.mem "candidate_vbmm" 0=f32Cell zero32 := by
  let a := prepareCandidate2 rest (128) (128) (64) s
  have init : Trace (model rest) b (startCandidate2 (128) (128) (64)) s a.val :=
    ⟨a.property,safePrepareCandidate2 rest (128) (128) (64) s b⟩
  have mem : a.val.mem=s.mem := by unfold a prepareCandidate2; rfl
  have frame : MatrixFrame "candidate_vbmm" s a.val := fun r i _ => congrFun (congrFun mem r) i
  have each (g : Nat) (u : State Word) (inside : g<8) (axes : AxesCandidate2 128 128 64 u) :
      ∃ t, Trace (model rest) b (bodyCandidate2 (128) (128) (64)) (u.setReg "r2_group" .nat [] (fun _=>g)) t
        ∧ AxesCandidate2 128 128 64 t ∧ GroupFrame "candidate_vbmm" 16384 g u t ∧
          (g=0 → MatrixFrame "candidate_vbmm" s u → t.mem "candidate_vbmm" 0=f32Cell zero32) := by
    obtain ⟨t,ran⟩ := candidate_dot_step2 rest b (128) (128) (64) u g axes (by decide) (by decide) inside
      (fit "candidate_vto_copy" 65536 (by decide))
      (fit "candidate_vto_copy_1" 8192 (by decide))
      (fit "candidate_vbmm" 131072 (by decide))
    refine ⟨t,ran.trace,ran.axes,ran.frame,?_⟩
    intro first prior
    subst g
    have seen := ran.output ((0:Fin 128),(0:Fin 128),PUnit.unit)
    simp only [dotAddress2,Fin.val_zero,Nat.zero_mul,Nat.zero_add] at seen
    have q : CandidateQueryPrefix u := by intro j; rw [prior "candidate_vto_copy" j.val (by decide)]; exact query j
    have k : CandidateKeyZero u := by intro j; rw [prior "candidate_vto_copy_1" j.val (by decide)]; exact key j
    exact seen.trans (first_candidate_score_dot rest u q k)
  obtain ⟨t,tail,done,observed⟩ := first_cell_after_grouped (model rest) b "r2_group" 8 16384
    (by decide) (by decide) (bodyCandidate2 (128) (128) (64)) "candidate_vbmm" (f32Cell zero32) (AxesCandidate2 128 128 64)
    s a.val (preparedCandidate2 rest (128) (128) (64) s) frame each
  refine ⟨t,?_,done,observed⟩
  rw [←widthCandidate2_exact,splitCandidate2]
  exact init.concat tail

#axiomsClean first_candidate_score_dot
#axiomsClean execute_candidate2_grouped
end
end VeriTile.Triton.FP.FA4MLA.Prefill
