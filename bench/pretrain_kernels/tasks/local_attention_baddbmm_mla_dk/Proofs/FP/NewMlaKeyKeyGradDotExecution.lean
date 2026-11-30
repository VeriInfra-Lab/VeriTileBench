import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeyKeyGradDotCompute
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.TiledDot
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def newMlaKeyKeyGradDotMatrix (mla : Bool) (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [192,128]) : Cell Carrier :=
  Cell.mk .bf16 (newMlaKeyKeyGradDotStoredWord (profile mla rest)
    (oracle rest 192 128 128 (newMlaKeyKeyGradDotInputA s cur) (newMlaKeyKeyGradDotInputB s cur)) i)

theorem newMlaKeyKeyGradDot_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaKeyKeyGradDotReady s cur) :
    (newMlaKeyKeyGradDotLoadBRun M s cur h).val.regs .bf16 [192,128] "r10_left"=s.regs .bf16 [192,128] "r10_left" := by
  simp [newMlaKeyKeyGradDotLoadBRun,State.setReg]

attribute [local irreducible] newMlaKeyKeyGradDotPublish newMlaKeyKeyGradDotLoadARun newMlaKeyKeyGradDotLoadBRun

theorem newMlaKeyKeyGradDot_iterates (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : TiledDot.Axes 192 128 128 "r10_row" "r10_col" "r10_lane" s)
    (reads : ∀ region : RegionName, region ≠ "candidate_vbmm_2" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<8) (left : 196608≤bnd "input0") (right : 131072≤bnd "candidate_vto_copy_3")
    (output : 196608≤bnd "candidate_vbmm_2") :
    let M := profile mla rest
    ∃ t, Trace M bnd newMlaKeyKeyGradDotLoop (s.setReg "r10_group" .nat [] (fun _=>cur)) t ∧
      TiledDot.Axes 192 128 128 "r10_row" "r10_col" "r10_lane" t ∧
      TiledDot.GroupFrame [192,128] "candidate_vbmm_2" cur (cur+1) s t ∧
      ∀ i, t.mem "candidate_vbmm_2" (TiledDot.offset [192,128] cur i)=newMlaKeyKeyGradDotMatrix mla rest start cur i := by
  let M := profile mla rest
  let active := s.setReg "r10_group" .nat [] (fun _=>cur)
  have h : NewMlaKeyKeyGradDotReady active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := newMlaKeyKeyGradDotLoadARun M active cur h
  have ha : NewMlaKeyKeyGradDotReady a.val cur := newMlaKeyKeyGradDotLoadA_ready M active cur h
  let b := newMlaKeyKeyGradDotLoadBRun M a.val cur ha
  have hb : NewMlaKeyKeyGradDotReady b.val cur := newMlaKeyKeyGradDotLoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := newMlaKeyKeyGradDotLoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (newMlaKeyKeyGradDotLoadB_mem M a.val cur ha).trans aMem
  let xs := newMlaKeyKeyGradDotInputA start cur
  let ys := newMlaKeyKeyGradDotInputB start cur
  have oldX : newMlaKeyKeyGradDotInputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "input0" (by decide) _
  have oldY : newMlaKeyKeyGradDotInputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "candidate_vto_copy_3" (by decide) _
  have lx : b.val.regs .bf16 [192,128] "r10_left"=some xs := by
    rw [newMlaKeyKeyGradDot_keeps_left M a.val cur ha,newMlaKeyKeyGradDotLoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [128,128] "r10_right"=some ys := by
    rw [newMlaKeyKeyGradDotLoadB_reg M a.val cur ha,oldY]
  let z := oracle rest 192 128 128 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_supported mla rest prec xs ys
  let f := newMlaKeyKeyGradDotPublish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd newMlaKeyKeyGradDotLoadA active a.val :=
    ⟨a.property,newMlaKeyKeyGradDotLoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd newMlaKeyKeyGradDotLoadB a.val b.val :=
    ⟨b.property,newMlaKeyKeyGradDotLoadB_safe M a.val cur ha bnd right⟩
  have publish : Trace M bnd newMlaKeyKeyGradDotCompute b.val f.val :=
    ⟨f.property,newMlaKeyKeyGradDot_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,newMlaKeyKeyGradDot_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    newMlaKeyKeyGradDot_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [newMlaKeyKeyGradDot_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (newMlaKeyKeyGradDot_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem newMlaKeyKeyGradDot_execution (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 196608≤bounds "input0") (right : 131072≤bounds "candidate_vto_copy_3") (dest : 196608≤bounds "candidate_vbmm_2") :
    ∃ t, Trace (profile mla rest) bounds newMlaKeyKeyGradDot.surfaceBody s t ∧
      TiledDot.GroupFrame [192,128] "candidate_vbmm_2" 0 8 s t ∧
      ∀ g, g < 8 → ∀ i, t.mem "candidate_vbmm_2" (TiledDot.offset [192,128] g i)=newMlaKeyKeyGradDotMatrix mla rest s g i := by
  let M := profile mla rest
  let head := newMlaKeyKeyGradDotPrepare M s
  have headTrace : Trace M bounds newMlaKeyKeyGradDotHead s head.val :=
    ⟨head.property,newMlaKeyKeyGradDot_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    TiledDot.Axes 192 128 128 "r10_row" "r10_col" "r10_lane" t ∧
    ∀ region : RegionName, region ≠ "candidate_vbmm_2" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨newMlaKeyKeyGradDot_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<8) (inv : invariant z) :
      ∃ u, run M newMlaKeyKeyGradDotLoop (z.setReg "r10_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds newMlaKeyKeyGradDotLoop (z.setReg "r10_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ TiledDot.GroupFrame [192,128] "candidate_vbmm_2" cur (cur+1) z u ∧
        ∀ i, u.mem "candidate_vbmm_2" (TiledDot.offset [192,128] cur i)=newMlaKeyKeyGradDotMatrix mla rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      newMlaKeyKeyGradDot_iterates mla rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := TiledDot.group_range [192,128] M bounds "r10_group" newMlaKeyKeyGradDotLoop 8
    "candidate_vbmm_2" (newMlaKeyKeyGradDotMatrix mla rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [newMlaKeyKeyGradDot_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean newMlaKeyKeyGradDot_execution
end
end VeriTile.Triton.FP.BaddbmmMask
