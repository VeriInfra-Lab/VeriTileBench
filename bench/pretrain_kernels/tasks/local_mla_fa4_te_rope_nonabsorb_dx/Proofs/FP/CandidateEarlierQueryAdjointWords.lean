import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateEarlierQueryAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.SignedQueryDot
import bench.support.FP.DenseTile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateEarlierQueryAdjoint

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs model fp canonical_fp32_load indexed_loop)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_nonabsorb_wgrad.StandardPack (Head32)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 13000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

private abbrev caps := BufferBounds.bounds
private abbrev Zero (s : State Word) (port : RegionName) (n : Nat) :=
  MemoryAs s port n (fun _ => fp zero32)

private def address {m n : Nat} (g : Nat) (i : TileIndex [m,n]) : Nat :=
  g * 24576 + i.1.val * 192 + i.2.1.val

private theorem injective_address (m n g : Nat) (cols : n ≤ 192) :
    Function.Injective (@address m n g) := by
  intro x y eq
  have h1 := x.2.1.isLt
  have h2 := y.2.1.isLt
  unfold address at eq
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private theorem words (M : Algebra Word) (m n : Nat) (s : State Word) (g : Nat) (axes : Axes m n s)
    (cols : n ≤ 192) (left : Zero s "candidate_vmul_26" 131072)
    (right : Head32 s "candidate_vto_copy_29" 196608 Bool.false) (i : TileIndex [m,n]) :
    (group_run M m n s g axes).val.mem "candidate_vbmm_15" (address g i) = fp zero32 := by
  simp only [group_run]
  erw [State.scatter_readback "candidate_vbmm_15" (address g) _ _ i (injective_address m n g cols)]
  try dsimp only
  try simp only [canonical_fp32_load]
  apply congrArg (Cell.mk .real)
  apply SignedQueryDot.dot M
  intro j
  try dsimp only
  apply SignedQueryDot.term left right
  · have live := j.isLt
    omega
  · have col := i.2.1.isLt
    have live := j.isLt
    omega

private theorem frame (M : Algebra Word) (m n : Nat) (s : State Word) (g : Nat) (axes : Axes m n s)
    (r : RegionName) (i : Nat)
    (outside : r ≠ "candidate_vbmm_15" ∨ ∀ j : TileIndex [m,n], i ≠ address g j) :
    (group_run M m n s g axes).val.mem r i = s.mem r i := by
  simp only [group_run]
  exact State.scatter_frame "candidate_vbmm_15" (address g) _ _ r i
    (outside.imp_right (fun no j _ => no j)) _

private structure Progress (start : State Word) (g : Nat) (s : State Word) : Prop where
  axes : Axes 128 192 s
  data : Zero s "candidate_vbmm_15" (g * 24576)
  frame : ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vbmm_15" → s.mem r i = start.mem r i

attribute [local irreducible] prepare group_run in
theorem execute_zero (M : Algebra Word) (s : State Word)
    (left : Zero s "candidate_vmul_26" 131072) (right : Head32 s "candidate_vto_copy_29" 196608 Bool.false) :
    ∃ t, Trace (model M) caps ((Kernels.candidate.surfaceBody.drop 534).take 4) s t ∧
      Zero t "candidate_vbmm_15" 196608 := by
  let a := prepare M 128 192 s
  have start : Trace (model M) caps (axesCode 128 192) s a.val :=
    ⟨a.property,prepare_safe M 128 192 s caps⟩
  have same : a.val.mem = s.mem := by unfold a prepare; rfl
  have initial : Progress s 0 a.val := by
    refine ⟨axes_ready M 128 192 s,?_ ,?_⟩
    · intro i inside
      omega
    · intro r i _
      exact congrFun (congrFun same r) i
  have advance (g : Nat) (p : State Word) (live : g < 8) (known : Progress s g p) :
      ∃ t, Trace (model M) caps (groupCode 128 192)
        (p.setReg "r103_group" .nat [] (fun _ => g)) t ∧ Progress s (g+1) t := by
    let t := group_run M 128 192 p g known.axes
    have ran : Trace (model M) caps (groupCode 128 192)
        (p.setReg "r103_group" .nat [] (fun _ => g)) t.val :=
      ⟨t.property,group_safe M 128 192 p g known.axes caps (Nat.le_refl _) (Nat.le_refl _) live
        (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
    have aLeft : Zero p "candidate_vmul_26" 131072 := fun i inside =>
      (known.frame "candidate_vmul_26" i (by decide)).trans (left i inside)
    have aRight : Head32 p "candidate_vto_copy_29" 196608 Bool.false := by
      intro i inside
      rw [known.frame "candidate_vto_copy_29" i (by decide)]
      exact right i inside
    refine ⟨t.val,ran,keep_axes M 128 192 p g known.axes,?_,?_⟩
    · intro i inside
      by_cases earlier : i < g*24576
      · have disjoint (j : TileIndex [128,192]) : i ≠ address g j := by unfold address; omega
        exact (frame M 128 192 p g known.axes "candidate_vbmm_15" i (Or.inr disjoint)).trans
          (known.data i earlier)
      · let cell : TileIndex [128,192] :=
          (⟨(i-g*24576)/192,by omega⟩,⟨i%192,Nat.mod_lt _ (by decide)⟩,PUnit.unit)
        have located : address g cell = i := by dsimp only [address,cell]; omega
        exact (congrArg (t.val.mem "candidate_vbmm_15") located).symm.trans
          (words M 128 192 p g known.axes (Nat.le_refl _) aLeft aRight cell)
    · intro r i other
      exact (frame M 128 192 p g known.axes r i (Or.inl other)).trans (known.frame r i other)
  obtain ⟨t, tail, final⟩ := indexed_loop (model M) caps "r103_group" 8 (groupCode 128 192)
    (Progress s) a.val initial advance
  exact ⟨t, pin (start.concat tail) ((partition 128 192).symm.trans source), final.data⟩

#axiomsClean execute_zero
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateEarlierQueryAdjoint
