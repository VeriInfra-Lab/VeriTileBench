import bench.pretrain_kernels.tasks.local_attention_baddbmm_dq.Proofs.FP.OldQueryQueryGradDotCompute
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.GroupLoop
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def oldQueryQueryGradDotMatrix (mla : Bool) (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 (oldQueryQueryGradDotStoredWord (profile mla rest)
    (oracle rest 128 128 128 (oldQueryQueryGradDotInputA s cur) (oldQueryQueryGradDotInputB s cur)) i)

theorem oldQueryQueryGradDot_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldQueryQueryGradDotReady s cur) :
    (oldQueryQueryGradDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r12_left"=s.regs .bf16 [128,128] "r12_left" := by
  simp [oldQueryQueryGradDotLoadBRun,State.setReg]

attribute [local irreducible] oldQueryQueryGradDotPublish oldQueryQueryGradDotLoadARun oldQueryQueryGradDotLoadBRun

theorem oldQueryQueryGradDot_iterates (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : DotAxes 128 "r12_row" "r12_col" "r12_lane" s)
    (reads : ∀ region : RegionName, region ≠ "vbmm_3" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<32) (left : 524288≤bnd "vmul_1") (right : 262144≤bnd "input1")
    (output : 524288≤bnd "vbmm_3") :
    let M := profile mla rest
    ∃ t, Trace M bnd oldQueryQueryGradDotLoop (s.setReg "r12_group" .nat [] (fun _=>cur)) t ∧
      DotAxes 128 "r12_row" "r12_col" "r12_lane" t ∧
      GroupFrame "vbmm_3" cur (cur+1) s t ∧
      ∀ i, t.mem "vbmm_3" (dotOffset cur i)=oldQueryQueryGradDotMatrix mla rest start cur i := by
  let M := profile mla rest
  let active := s.setReg "r12_group" .nat [] (fun _=>cur)
  have h : OldQueryQueryGradDotReady active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := oldQueryQueryGradDotLoadARun M active cur h
  have ha : OldQueryQueryGradDotReady a.val cur := oldQueryQueryGradDotLoadA_ready M active cur h
  let b := oldQueryQueryGradDotLoadBRun M a.val cur ha
  have hb : OldQueryQueryGradDotReady b.val cur := oldQueryQueryGradDotLoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := oldQueryQueryGradDotLoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (oldQueryQueryGradDotLoadB_mem M a.val cur ha).trans aMem
  let xs := oldQueryQueryGradDotInputA start cur
  let ys := oldQueryQueryGradDotInputB start cur
  have oldX : oldQueryQueryGradDotInputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "vmul_1" (by decide) _
  have oldY : oldQueryQueryGradDotInputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "input1" (by decide) _
  have lx : b.val.regs .bf16 [128,128] "r12_left"=some xs := by
    rw [oldQueryQueryGradDot_keeps_left M a.val cur ha,oldQueryQueryGradDotLoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [128,128] "r12_right"=some ys := by
    rw [oldQueryQueryGradDotLoadB_reg M a.val cur ha,oldY]
  let z := oracle rest 128 128 128 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_supported mla rest prec xs ys
  let f := oldQueryQueryGradDotPublish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd oldQueryQueryGradDotLoadA active a.val :=
    ⟨a.property,oldQueryQueryGradDotLoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd oldQueryQueryGradDotLoadB a.val b.val :=
    ⟨b.property,oldQueryQueryGradDotLoadB_safe M a.val cur ha bnd right inside⟩
  have publish : Trace M bnd oldQueryQueryGradDotCompute b.val f.val :=
    ⟨f.property,oldQueryQueryGradDot_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,oldQueryQueryGradDot_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    oldQueryQueryGradDot_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [oldQueryQueryGradDot_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (oldQueryQueryGradDot_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem oldQueryQueryGradDot_execution (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 524288≤bounds "vmul_1") (right : 262144≤bounds "input1") (dest : 524288≤bounds "vbmm_3") :
    ∃ t, Trace (profile mla rest) bounds oldQueryQueryGradDot.surfaceBody s t ∧
      GroupFrame "vbmm_3" 0 32 s t ∧
      ∀ g, g < 32 → ∀ i, t.mem "vbmm_3" (dotOffset g i)=oldQueryQueryGradDotMatrix mla rest s g i := by
  let M := profile mla rest
  let head := oldQueryQueryGradDotPrepare M s
  have headTrace : Trace M bounds oldQueryQueryGradDotHead s head.val :=
    ⟨head.property,oldQueryQueryGradDot_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    DotAxes 128 "r12_row" "r12_col" "r12_lane" t ∧
    ∀ region : RegionName, region ≠ "vbmm_3" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨oldQueryQueryGradDot_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<32) (inv : invariant z) :
      ∃ u, run M oldQueryQueryGradDotLoop (z.setReg "r12_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds oldQueryQueryGradDotLoop (z.setReg "r12_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ GroupFrame "vbmm_3" cur (cur+1) z u ∧
        ∀ i, u.mem "vbmm_3" (dotOffset cur i)=oldQueryQueryGradDotMatrix mla rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      oldQueryQueryGradDot_iterates mla rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := group_range M bounds "r12_group" oldQueryQueryGradDotLoop 32
    "vbmm_3" (oldQueryQueryGradDotMatrix mla rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [oldQueryQueryGradDot_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean oldQueryQueryGradDot_execution
end
end VeriTile.Triton.FP.BaddbmmMask
