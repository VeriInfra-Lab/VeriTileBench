import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.PairedLoop

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 13000000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem score_bf16 {m k n : Nat} (rest : Algebra Word) (positive : 0<k)
    (lhs : Values Word .bf16 [m,k]) (rhs : Values Word .bf16 [k,n]) (i : TileIndex [m,n])
    (left : ∀ l : Fin k, lhs (i.1,l,PUnit.unit) =
      store16 (headLane Bool.true (decide (l.val=0))))
    (right : ∀ l : Fin k, rhs (l,i.2.1,PUnit.unit) =
      store16 (headLane Bool.false (decide (l.val=0)))) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] lhs rhs i)) = bf positiveInf16 := by
  have value : values (scalar (arithmetic rest)) .bf16 .bf16 [] lhs rhs i = store32 scoreWord := by
    apply sparse_dot_bf16 rest positive lhs rhs i scoreWord _ _ head_values.2.2.2.1 head_values.2.2.2.2.1
    · rw [left,right]
      exact head_values.2.2.1
    · intro l earlier
      rw [left,right]
      simp only [earlier,decide_false,headLane,Bool.false_eq_true,if_false]
      exact (show FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue plus16)
        (FP.cast .fp32 .ieeeValue plus16)=zero32 by decide +kernel)
  rw [value]
  change bf (FP.cast .bf16 .ieeeValue scoreWord)=_
  rw [head_values.2.2.2.2.2]

theorem score_fp32 {m k n : Nat} (rest : Algebra Word) (positive : 0<k)
    (lhs : Values Word .real [m,k]) (rhs : Values Word .real [k,n]) (i : TileIndex [m,n])
    (left : ∀ l : Fin k, lhs (i.1,l,PUnit.unit) =
      store32 (headLane32 Bool.true (decide (l.val=0))))
    (right : ∀ l : Fin k, rhs (l,i.2.1,PUnit.unit) =
      store32 (headLane32 Bool.false (decide (l.val=0)))) :
    Cell.mk .real ((model rest).cast (some .fp32) .real .real
      (values (scalar (arithmetic rest)) .fp32 .fp32 [] lhs rhs i)) = fp scoreWord := by
  have value : values (scalar (arithmetic rest)) .fp32 .fp32 [] lhs rhs i = store32 scoreWord := by
    apply sparse_dot_fp32 rest positive lhs rhs i scoreWord _ _ head_values.2.2.2.1 head_values.2.2.2.2.1
    · rw [left,right]
      exact head_values.2.2.1
    · intro l earlier
      rw [left,right]
      simp only [earlier,decide_false,headLane32,headLane,Bool.false_eq_true,if_false]
      exact (show FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue plus16)
        (FP.cast .fp32 .ieeeValue plus16)=zero32 by decide +kernel)
  rw [value]
  rfl

theorem indexed_loop {α : Type} [Inhabited α] (M : Algebra α) (b : RegionName→Nat)
    (loopReg : RegName) (n : Nat) (body : List ComputeStmt) (inv : Nat → State α → Prop)
    (s : State α) (initial : inv 0 s)
    (each : ∀ g p, g<n → inv g p → ∃ t,
      Trace M b body (p.setReg loopReg .nat [] (fun _=>g)) t ∧ inv (g+1) t) :
    ∃ t, Trace M b [.forRangeDyn loopReg (.constNat 0) (.constNat n) (.constNat 1) body] s t ∧ inv n t := by
  have next (g : Nat) (p q : State α) (fits : g<n) (valid : inv g p) :
      ∃ l r, Trace M b body (p.setReg loopReg .nat [] (fun _=>g)) l ∧
        Trace M b [] (q.setReg loopReg .nat [] (fun _=>g)) r ∧ inv (g+1) l := by
    obtain ⟨a,ran,known⟩ := each g p fits valid
    exact ⟨a,q.setReg loopReg .nat [] (fun _=>g),ran,⟨by simp [run],by simp [Safety.traceSafeList]⟩,known⟩
  obtain ⟨l,_,ran,_,valid⟩ := FA4NativeNorm.paired_loop M b loopReg n body []
    (fun g p _=>inv g p) next s s initial
  exact ⟨l,ran,valid⟩

theorem memory_preserve {s t : State Word} {out r : RegionName} {size cap : Nat}
    {v : Nat → Cell Word}
    (frame : ∀ (name : RegionName) off, name≠out ∨ size≤off → t.mem name off=s.mem name off)
    (different : r≠out) (known : MemoryAs s r cap v) :
    MemoryAs t r cap v := by
  intro i inside
  exact (frame r i (Or.inl different)).trans (known i inside)

#axiomsClean score_bf16
#axiomsClean score_fp32
#axiomsClean indexed_loop
#axiomsClean memory_preserve
end
end VeriTile.Triton.FP.NonAbsorbWideScore
