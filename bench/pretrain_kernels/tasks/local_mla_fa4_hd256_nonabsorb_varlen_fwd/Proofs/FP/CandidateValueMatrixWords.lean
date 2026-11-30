import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.CandidateValueMatrixCode

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateMatrix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

theorem injCandidate50 (rows cols : Nat) (group : Nat) (fit : cols≤2048) :
    Function.Injective (fun j : TileIndex [rows,cols] => group*262144+ j.1.val*2048+j.2.1.val) := by
  intro ⟨r,c,u⟩ ⟨r',c',u'⟩ same
  have h1 := c.isLt
  have h2 := c'.isLt
  change group*262144+ r.val*2048+c.val=group*262144+ r'.val*2048+c'.val at same
  have a : r=r' := Fin.ext (by omega)
  have b : c=c' := Fin.ext (by omega)
  subst r'
  subst c'
  cases u
  cases u'
  rfl

theorem wordsCandidate50 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (group : Nat) (axes : AxesCandidate50 rows cols s) (rowsFit : rows≤128) (colsFit : cols≤2048)
    (inputs : MemoryAs s "candidate_vto_copy_21" 32768 (fun _=>bf one16))
    (weights : MemoryAs s "candidate_vto_copy_5" 917504
      (fun a=>bf (if a/256%448=0 ∧ a%256=0 then keyWord else plus16))) (i : TileIndex [rows,cols]) :
    (workCandidate50 rest rows cols s group axes).val.mem "candidate_vbmm_1" (group*262144+ i.1.val*2048+i.2.1.val)=
      bf (headLane Bool.false (decide (False))) := by
  simp only [workCandidate50]
  erw [State.scatter_readback (shape:=[rows,cols]) "candidate_vbmm_1" (fun j=>group*262144+ j.1.val*2048+j.2.1.val)
    _ _ i (injCandidate50 rows cols group colsFit)]
  try dsimp only
  have lhs (l : Fin 256) :
      (s.mem "candidate_vto_copy_21" ((i.1.val*256+l.val)/256%128*256+l.val%256)).read .bf16=store16 one16 := by
    have r := i.1.isLt
    have lane := l.isLt
    rw [inputs _ (by omega),read_bf]
  have rhs (l : Fin 256) :
      (s.mem "candidate_vto_copy_5" ((l.val*2048+i.2.1.val)/256%8*114688+(l.val*2048+i.2.1.val)%256*256+(l.val*2048+i.2.1.val)/2048%256+49152)).read .bf16 =
        store16 (headLane Bool.false (decide (False ∧ l.val=0))) := by
    have c := i.2.1.isLt
    have lane := l.isLt
    rw [weights _ (by omega),read_bf]
    have selection : (((l.val*2048+i.2.1.val)/256%8*114688+(l.val*2048+i.2.1.val)%256*256+(l.val*2048+i.2.1.val)/2048%256+49152)/256%448=0 ∧ ((l.val*2048+i.2.1.val)/256%8*114688+(l.val*2048+i.2.1.val)%256*256+(l.val*2048+i.2.1.val)/2048%256+49152)%256=0) ↔
      False ∧ l.val=0 := by
      have rowStride : (l.val*2048+i.2.1.val)/2048=l.val := by omega
      have sublane : (l.val*2048+i.2.1.val)%256=i.2.1.val%256 := by omega
      have head : (l.val*2048+i.2.1.val)/256%8=i.2.1.val/256 := by omega
      rw [rowStride,sublane,head,Nat.mod_eq_of_lt lane]
      have quotient : (i.2.1.val/256*114688+i.2.1.val%256*256+l.val+49152)/256 =
          i.2.1.val/256*448+i.2.1.val%256+192 := by omega
      rw [quotient]
      have high : (i.2.1.val/256*448+i.2.1.val%256+192)%448=i.2.1.val%256+192 := by omega
      rw [high]
      simp only [false_and,iff_false]
      intro chosen
      have positive : 0 < i.2.1.val%256+192 := by omega
      exact (Nat.ne_of_gt positive) chosen.1
    by_cases h : False ∧ l.val=0
    · have selected := selection.mpr h
      rw [if_pos selected,show decide (False ∧ l.val=0)=Bool.true from decide_eq_true h]
      rfl
    · have unselected : ¬ (((l.val*2048+i.2.1.val)/256%8*114688+(l.val*2048+i.2.1.val)%256*256+(l.val*2048+i.2.1.val)/2048%256+49152)/256%448=0 ∧ ((l.val*2048+i.2.1.val)/256%8*114688+(l.val*2048+i.2.1.val)%256*256+(l.val*2048+i.2.1.val)/2048%256+49152)%256=0) :=
        fun selected => h (selection.mp selected)
      rw [if_neg unselected,show decide (False ∧ l.val=0)=Bool.false from decide_eq_false h]
      rfl
  apply head_projection_word rest (show 0<256 by decide) _ _ _ Bool.false
  · intro l
    simpa only using lhs l
  · simpa using rhs (0 : Fin 256)
  · intro l nonzero
    simpa only [nonzero,and_false] using rhs l

#axiomsClean wordsCandidate50
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateMatrix
