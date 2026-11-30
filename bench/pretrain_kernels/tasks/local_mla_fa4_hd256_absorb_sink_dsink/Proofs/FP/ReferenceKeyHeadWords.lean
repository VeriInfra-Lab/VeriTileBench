import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.DotWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.ReferenceKeyHeadCode

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.KeyOutput
open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

theorem injOriginal37 (rows cols : Nat)  (fit : cols≤3584) :
    Function.Injective (fun j : TileIndex [rows,cols] =>  j.1.val*3584+j.2.1.val) := by
  intro ⟨r,c,u⟩ ⟨r',c',u'⟩ same
  have h1 := c.isLt
  have h2 := c'.isLt
  change  r.val*3584+c.val= r'.val*3584+c'.val at same
  have a : r=r' := Fin.ext (by omega)
  have b : c=c' := Fin.ext (by omega)
  subst r'
  subst c'
  cases u
  cases u'
  rfl

theorem wordsOriginal37 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
     (axes : AxesOriginal37 rows cols s) (rowsFit : rows≤256) (colsFit : cols≤3584)
    (inputs : MemoryAs s "vto_copy_22" 131072 (fun _=>bf ScoreWitness.keyLatent))
    (weights : MemoryAs s "vto_copy_5" 1835008
      (fun a=>bf (if a/512%448=0 ∧ a%512=0 then ScoreWitness.keyWeight else plus16))) (i : TileIndex [rows,cols]) :
    (workOriginal37 rest rows cols s  axes).val.mem "vmm_3" ( i.1.val*3584+i.2.1.val)=
      bf (headLane Bool.false (decide (i.2.1.val%448=0))) := by
  simp only [workOriginal37]
  erw [State.scatter_readback (shape:=[rows,cols]) "vmm_3" (fun j=> j.1.val*3584+j.2.1.val)
    _ _ i (injOriginal37 rows cols  colsFit)]
  try dsimp only
  have lhs (l : Fin 512) :
      (s.mem "vto_copy_22" ((i.1.val*512+l.val)/65536%2*65536+(i.1.val*512+l.val)/512%128*512+l.val%512)).read .bf16=store16 ScoreWitness.keyLatent := by
    have r := i.1.isLt
    have lane := l.isLt
    rw [inputs _ (by omega),read_bf]
  have rhs (l : Fin 512) :
      (s.mem "vto_copy_5" (i.2.1.val%3584*512+l.val%512)).read .bf16 =
        store16 (DotWords.keyWeight (decide (i.2.1.val%448=0 ∧ l.val=0))) := by
    have c := i.2.1.isLt
    have lane := l.isLt
    rw [weights _ (by omega),read_bf]
    have selection : ((i.2.1.val%3584*512+l.val%512)/512%448=0 ∧ (i.2.1.val%3584*512+l.val%512)%512=0) ↔
      i.2.1.val%448=0 ∧ l.val=0 := by
      omega
    by_cases h : i.2.1.val%448=0 ∧ l.val=0
    · have selected := selection.mpr h
      rw [if_pos selected,show decide (i.2.1.val%448=0 ∧ l.val=0)=Bool.true from decide_eq_true h]
      rfl
    · have unselected : ¬ ((i.2.1.val%3584*512+l.val%512)/512%448=0 ∧ (i.2.1.val%3584*512+l.val%512)%512=0) :=
        fun selected => h (selection.mp selected)
      rw [if_neg unselected,show decide (i.2.1.val%448=0 ∧ l.val=0)=Bool.false from decide_eq_false h]
      rfl
  apply DotWords.projected_key rest (show 0<512 by decide) _ _ _
  · intro l
    simpa only using lhs l
  · simpa using rhs (0 : Fin 512)
  · intro l nonzero
    simpa only [nonzero, and_false, decide_false, DotWords.keyWeight, Bool.false_eq_true, if_false] using rhs l

#axiomsClean wordsOriginal37
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.KeyOutput
