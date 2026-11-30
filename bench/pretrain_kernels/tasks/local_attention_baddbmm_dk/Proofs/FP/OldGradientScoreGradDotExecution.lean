import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.OldGradientScoreGradDotCompute
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.GroupLoop
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def oldGradientScoreGradDotMatrix (mla : Bool) (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 (oldGradientScoreGradDotStoredWord (profile mla rest)
    (oracle rest 128 128 128 (oldGradientScoreGradDotInputA s cur) (oldGradientScoreGradDotInputB s cur)) i)

theorem oldGradientScoreGradDot_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldGradientScoreGradDotReady s cur) :
    (oldGradientScoreGradDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r7_left"=s.regs .bf16 [128,128] "r7_left" := by
  simp [oldGradientScoreGradDotLoadBRun,State.setReg]

attribute [local irreducible] oldGradientScoreGradDotPublish oldGradientScoreGradDotLoadARun oldGradientScoreGradDotLoadBRun

theorem oldGradientScoreGradDot_iterates (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : DotAxes 128 "r7_row" "r7_col" "r7_lane" s)
    (reads : ∀ region : RegionName, region ≠ "vbmm_2" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<32) (left : 524288≤bnd "input3") (right : 262144≤bnd "input2")
    (output : 524288≤bnd "vbmm_2") :
    let M := profile mla rest
    ∃ t, Trace M bnd oldGradientScoreGradDotLoop (s.setReg "r7_group" .nat [] (fun _=>cur)) t ∧
      DotAxes 128 "r7_row" "r7_col" "r7_lane" t ∧
      GroupFrame "vbmm_2" cur (cur+1) s t ∧
      ∀ i, t.mem "vbmm_2" (dotOffset cur i)=oldGradientScoreGradDotMatrix mla rest start cur i := by
  let M := profile mla rest
  let active := s.setReg "r7_group" .nat [] (fun _=>cur)
  have h : OldGradientScoreGradDotReady active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := oldGradientScoreGradDotLoadARun M active cur h
  have ha : OldGradientScoreGradDotReady a.val cur := oldGradientScoreGradDotLoadA_ready M active cur h
  let b := oldGradientScoreGradDotLoadBRun M a.val cur ha
  have hb : OldGradientScoreGradDotReady b.val cur := oldGradientScoreGradDotLoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := oldGradientScoreGradDotLoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (oldGradientScoreGradDotLoadB_mem M a.val cur ha).trans aMem
  let xs := oldGradientScoreGradDotInputA start cur
  let ys := oldGradientScoreGradDotInputB start cur
  have oldX : oldGradientScoreGradDotInputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "input3" (by decide) _
  have oldY : oldGradientScoreGradDotInputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "input2" (by decide) _
  have lx : b.val.regs .bf16 [128,128] "r7_left"=some xs := by
    rw [oldGradientScoreGradDot_keeps_left M a.val cur ha,oldGradientScoreGradDotLoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [128,128] "r7_right"=some ys := by
    rw [oldGradientScoreGradDotLoadB_reg M a.val cur ha,oldY]
  let z := oracle rest 128 128 128 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_supported mla rest prec xs ys
  let f := oldGradientScoreGradDotPublish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd oldGradientScoreGradDotLoadA active a.val :=
    ⟨a.property,oldGradientScoreGradDotLoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd oldGradientScoreGradDotLoadB a.val b.val :=
    ⟨b.property,oldGradientScoreGradDotLoadB_safe M a.val cur ha bnd right inside⟩
  have publish : Trace M bnd oldGradientScoreGradDotCompute b.val f.val :=
    ⟨f.property,oldGradientScoreGradDot_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,oldGradientScoreGradDot_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    oldGradientScoreGradDot_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [oldGradientScoreGradDot_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (oldGradientScoreGradDot_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem oldGradientScoreGradDot_execution (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 524288≤bounds "input3") (right : 262144≤bounds "input2") (dest : 524288≤bounds "vbmm_2") :
    ∃ t, Trace (profile mla rest) bounds oldGradientScoreGradDot.surfaceBody s t ∧
      GroupFrame "vbmm_2" 0 32 s t ∧
      ∀ g, g < 32 → ∀ i, t.mem "vbmm_2" (dotOffset g i)=oldGradientScoreGradDotMatrix mla rest s g i := by
  let M := profile mla rest
  let head := oldGradientScoreGradDotPrepare M s
  have headTrace : Trace M bounds oldGradientScoreGradDotHead s head.val :=
    ⟨head.property,oldGradientScoreGradDot_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    DotAxes 128 "r7_row" "r7_col" "r7_lane" t ∧
    ∀ region : RegionName, region ≠ "vbmm_2" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨oldGradientScoreGradDot_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<32) (inv : invariant z) :
      ∃ u, run M oldGradientScoreGradDotLoop (z.setReg "r7_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds oldGradientScoreGradDotLoop (z.setReg "r7_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ GroupFrame "vbmm_2" cur (cur+1) z u ∧
        ∀ i, u.mem "vbmm_2" (dotOffset cur i)=oldGradientScoreGradDotMatrix mla rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      oldGradientScoreGradDot_iterates mla rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := group_range M bounds "r7_group" oldGradientScoreGradDotLoop 32
    "vbmm_2" (oldGradientScoreGradDotMatrix mla rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [oldGradientScoreGradDot_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean oldGradientScoreGradDot_execution
end
end VeriTile.Triton.FP.BaddbmmMask
