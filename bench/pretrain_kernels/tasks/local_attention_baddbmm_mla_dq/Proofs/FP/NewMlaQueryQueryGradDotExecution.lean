import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.NewMlaQueryQueryGradDotCompute
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.TiledDot
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def newMlaQueryQueryGradDotMatrix (mla : Bool) (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,192]) : Cell Carrier :=
  Cell.mk .bf16 (newMlaQueryQueryGradDotStoredWord (profile mla rest)
    (oracle rest 128 128 192 (newMlaQueryQueryGradDotInputA s cur) (newMlaQueryQueryGradDotInputB s cur)) i)

theorem newMlaQueryQueryGradDot_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaQueryQueryGradDotReady s cur) :
    (newMlaQueryQueryGradDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r10_left"=s.regs .bf16 [128,128] "r10_left" := by
  simp [newMlaQueryQueryGradDotLoadBRun,State.setReg]

attribute [local irreducible] newMlaQueryQueryGradDotPublish newMlaQueryQueryGradDotLoadARun newMlaQueryQueryGradDotLoadBRun

theorem newMlaQueryQueryGradDot_iterates (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : TiledDot.Axes 128 192 128 "r10_row" "r10_col" "r10_lane" s)
    (reads : ∀ region : RegionName, region ≠ "candidate_vbmm_2" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<8) (left : 131072≤bnd "candidate_vto_copy_3") (right : 196608≤bnd "input1")
    (output : 196608≤bnd "candidate_vbmm_2") :
    let M := profile mla rest
    ∃ t, Trace M bnd newMlaQueryQueryGradDotLoop (s.setReg "r10_group" .nat [] (fun _=>cur)) t ∧
      TiledDot.Axes 128 192 128 "r10_row" "r10_col" "r10_lane" t ∧
      TiledDot.GroupFrame [128,192] "candidate_vbmm_2" cur (cur+1) s t ∧
      ∀ i, t.mem "candidate_vbmm_2" (TiledDot.offset [128,192] cur i)=newMlaQueryQueryGradDotMatrix mla rest start cur i := by
  let M := profile mla rest
  let active := s.setReg "r10_group" .nat [] (fun _=>cur)
  have h : NewMlaQueryQueryGradDotReady active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := newMlaQueryQueryGradDotLoadARun M active cur h
  have ha : NewMlaQueryQueryGradDotReady a.val cur := newMlaQueryQueryGradDotLoadA_ready M active cur h
  let b := newMlaQueryQueryGradDotLoadBRun M a.val cur ha
  have hb : NewMlaQueryQueryGradDotReady b.val cur := newMlaQueryQueryGradDotLoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := newMlaQueryQueryGradDotLoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (newMlaQueryQueryGradDotLoadB_mem M a.val cur ha).trans aMem
  let xs := newMlaQueryQueryGradDotInputA start cur
  let ys := newMlaQueryQueryGradDotInputB start cur
  have oldX : newMlaQueryQueryGradDotInputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "candidate_vto_copy_3" (by decide) _
  have oldY : newMlaQueryQueryGradDotInputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "input1" (by decide) _
  have lx : b.val.regs .bf16 [128,128] "r10_left"=some xs := by
    rw [newMlaQueryQueryGradDot_keeps_left M a.val cur ha,newMlaQueryQueryGradDotLoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [128,192] "r10_right"=some ys := by
    rw [newMlaQueryQueryGradDotLoadB_reg M a.val cur ha,oldY]
  let z := oracle rest 128 128 192 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_supported mla rest prec xs ys
  let f := newMlaQueryQueryGradDotPublish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd newMlaQueryQueryGradDotLoadA active a.val :=
    ⟨a.property,newMlaQueryQueryGradDotLoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd newMlaQueryQueryGradDotLoadB a.val b.val :=
    ⟨b.property,newMlaQueryQueryGradDotLoadB_safe M a.val cur ha bnd right⟩
  have publish : Trace M bnd newMlaQueryQueryGradDotCompute b.val f.val :=
    ⟨f.property,newMlaQueryQueryGradDot_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,newMlaQueryQueryGradDot_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    newMlaQueryQueryGradDot_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [newMlaQueryQueryGradDot_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (newMlaQueryQueryGradDot_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem newMlaQueryQueryGradDot_execution (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 131072≤bounds "candidate_vto_copy_3") (right : 196608≤bounds "input1") (dest : 196608≤bounds "candidate_vbmm_2") :
    ∃ t, Trace (profile mla rest) bounds newMlaQueryQueryGradDot.surfaceBody s t ∧
      TiledDot.GroupFrame [128,192] "candidate_vbmm_2" 0 8 s t ∧
      ∀ g, g < 8 → ∀ i, t.mem "candidate_vbmm_2" (TiledDot.offset [128,192] g i)=newMlaQueryQueryGradDotMatrix mla rest s g i := by
  let M := profile mla rest
  let head := newMlaQueryQueryGradDotPrepare M s
  have headTrace : Trace M bounds newMlaQueryQueryGradDotHead s head.val :=
    ⟨head.property,newMlaQueryQueryGradDot_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    TiledDot.Axes 128 192 128 "r10_row" "r10_col" "r10_lane" t ∧
    ∀ region : RegionName, region ≠ "candidate_vbmm_2" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨newMlaQueryQueryGradDot_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<8) (inv : invariant z) :
      ∃ u, run M newMlaQueryQueryGradDotLoop (z.setReg "r10_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds newMlaQueryQueryGradDotLoop (z.setReg "r10_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ TiledDot.GroupFrame [128,192] "candidate_vbmm_2" cur (cur+1) z u ∧
        ∀ i, u.mem "candidate_vbmm_2" (TiledDot.offset [128,192] cur i)=newMlaQueryQueryGradDotMatrix mla rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      newMlaQueryQueryGradDot_iterates mla rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := TiledDot.group_range [128,192] M bounds "r10_group" newMlaQueryQueryGradDotLoop 8
    "candidate_vbmm_2" (newMlaQueryQueryGradDotMatrix mla rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [newMlaQueryQueryGradDot_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean newMlaQueryQueryGradDot_execution
end
end VeriTile.Triton.FP.BaddbmmMask
