import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.ProjectionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.MatrixCandidate26
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule

namespace VeriTile.Triton.FP.NonAbsorbWideScore.AbsorbKeyProjection
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 17000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

theorem injCandidate26 (rows cols : Nat) (fit : cols≤576) :
    Function.Injective (fun j : TileIndex [rows,cols] => j.1.val*576+j.2.1.val) := by
  intro ⟨r,c,u⟩ ⟨r',c',u'⟩ same
  have h1 := c.isLt
  have h2 := c'.isLt
  change r.val*576+c.val=r'.val*576+c'.val at same
  have a : r=r' := Fin.ext (by omega)
  have b : c=c' := Fin.ext (by omega)
  subst r'
  subst c'
  cases u
  cases u'
  rfl

theorem wordsCandidate26 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate26 rows cols s) (rowsFit : rows≤256) (colsFit : cols≤576)
    (inputs : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (weights : MemoryAs s "candidate_vto_copy_3" 294912
      (fun a=>bf (initialLatent (decide (a/512<512 ∧ a%512=0))))) (i : TileIndex [rows,cols]) :
    (workCandidate26 rest rows cols s axes).val.mem "candidate_vmm_2" (i.1.val*576+i.2.1.val)=
      bf (initialLatent (decide (i.2.1.val<512))) := by
  simp only [workCandidate26]
  refine (State.scatter_readback (shape:=[rows,cols]) "candidate_vmm_2" (fun j=>j.1.val*576+j.2.1.val)
    _ _ i (injCandidate26 rows cols colsFit)).trans ?_
  have lhs (l : Fin 512) :
      (s.mem "input0"
        (((i.1.val*512+l.val)/65536%2)*65536+((i.1.val*512+l.val)/512%128)*512+
          l.val%512)).read .bf16 = store16 (if l.val=0 then one16 else plus16) := by
    have h := i.1.isLt
    have hl := l.isLt
    have offset : (i.1.val*512+l.val)%512=l.val%512 := by omega
    rw [← offset,reform_token _ _ (by omega) hl,inputs _ (by omega),read_bf,token_index _ _ hl]
  have rhs (l : Fin 512) :
      (s.mem "candidate_vto_copy_3" (i.2.1.val%576*512+l.val%512)).read .bf16 =
        store16 (initialLatent (decide (i.2.1.val<512 ∧ l.val=0))) := by
    have h := i.2.1.isLt
    have hl := l.isLt
    rw [Nat.mod_eq_of_lt (show i.2.1.val<576 by omega),Nat.mod_eq_of_lt hl,weights _ (by omega),read_bf]
    have hd : (i.2.1.val*512+l.val)/512=i.2.1.val := by omega
    simp only [hd,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hl,true_and]
  apply initial_projection_word rest (show 0<512 by decide)
  · constructor
    · dsimp only
      simpa using lhs (0 : Fin 512)
    · dsimp only
      simpa using rhs (0 : Fin 512)
  · intro l tail
    constructor
    · dsimp only
      simpa only [if_neg tail] using lhs l
    · dsimp only
      simpa only [tail,and_false] using rhs l

#axiomsClean wordsCandidate26
end
end VeriTile.Triton.FP.NonAbsorbWideScore.AbsorbKeyProjection
