import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.ValueCandidate8Compute
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.GroupLoop
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def valueCandidate8Matrix (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 (valueCandidate8StoredWord (selected rest)
    (dot rest .bf16 (valueCandidate8InputA s cur) (valueCandidate8InputB s cur)) i)

theorem valueCandidate8_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : ValueCandidate8Ready s cur) :
    (valueCandidate8LoadBRun M s cur h).val.regs .bf16 [128,128] "r8_left"=s.regs .bf16 [128,128] "r8_left" := by
  simp [valueCandidate8LoadBRun,State.setReg]

attribute [local irreducible] valueCandidate8Publish valueCandidate8LoadARun valueCandidate8LoadBRun

theorem valueCandidate8_iterates (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : DotAxes 128 "r8_row" "r8_col" "r8_lane" s)
    (reads : ∀ region : RegionName, region ≠ "candidate_vbmm_2" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<8) (left : 131072≤bnd "candidate_vto_copy_2") (right : 131072≤bnd "input2")
    (output : 131072≤bnd "candidate_vbmm_2") :
    let M := selected rest
    ∃ t, Trace M bnd valueCandidate8Loop (s.setReg "r8_group" .nat [] (fun _=>cur)) t ∧
      DotAxes 128 "r8_row" "r8_col" "r8_lane" t ∧
      GroupFrame "candidate_vbmm_2" cur (cur+1) s t ∧
      ∀ i, t.mem "candidate_vbmm_2" (dotOffset cur i)=valueCandidate8Matrix rest start cur i := by
  let M := selected rest
  let active := s.setReg "r8_group" .nat [] (fun _=>cur)
  have h : ValueCandidate8Ready active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := valueCandidate8LoadARun M active cur h
  have ha : ValueCandidate8Ready a.val cur := valueCandidate8LoadA_ready M active cur h
  let b := valueCandidate8LoadBRun M a.val cur ha
  have hb : ValueCandidate8Ready b.val cur := valueCandidate8LoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := valueCandidate8LoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (valueCandidate8LoadB_mem M a.val cur ha).trans aMem
  let xs := valueCandidate8InputA start cur
  let ys := valueCandidate8InputB start cur
  have oldX : valueCandidate8InputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "candidate_vto_copy_2" (by decide) _
  have oldY : valueCandidate8InputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "input2" (by decide) _
  have lx : b.val.regs .bf16 [128,128] "r8_left"=some xs := by
    rw [valueCandidate8_keeps_left M a.val cur ha,valueCandidate8LoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [128,128] "r8_right"=some ys := by
    rw [valueCandidate8LoadB_reg M a.val cur ha,oldY]
  let z := dot rest .bf16 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_bf16 rest prec xs ys
  let f := valueCandidate8Publish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd valueCandidate8LoadA active a.val :=
    ⟨a.property,valueCandidate8LoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd valueCandidate8LoadB a.val b.val :=
    ⟨b.property,valueCandidate8LoadB_safe M a.val cur ha bnd right inside⟩
  have publish : Trace M bnd valueCandidate8Compute b.val f.val :=
    ⟨f.property,valueCandidate8_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,valueCandidate8_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    valueCandidate8_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [valueCandidate8_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (valueCandidate8_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem valueCandidate8_execution (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 131072≤bounds "candidate_vto_copy_2") (right : 131072≤bounds "input2") (dest : 131072≤bounds "candidate_vbmm_2") :
    ∃ t, Trace (selected rest) bounds Value.candidate8.surfaceBody s t ∧
      GroupFrame "candidate_vbmm_2" 0 8 s t ∧
      ∀ g, g < 8 → ∀ i, t.mem "candidate_vbmm_2" (dotOffset g i)=valueCandidate8Matrix rest s g i := by
  let M := selected rest
  let head := valueCandidate8Prepare M s
  have headTrace : Trace M bounds valueCandidate8Head s head.val :=
    ⟨head.property,valueCandidate8_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    DotAxes 128 "r8_row" "r8_col" "r8_lane" t ∧
    ∀ region : RegionName, region ≠ "candidate_vbmm_2" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨valueCandidate8_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<8) (inv : invariant z) :
      ∃ u, run M valueCandidate8Loop (z.setReg "r8_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds valueCandidate8Loop (z.setReg "r8_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ GroupFrame "candidate_vbmm_2" cur (cur+1) z u ∧
        ∀ i, u.mem "candidate_vbmm_2" (dotOffset cur i)=valueCandidate8Matrix rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      valueCandidate8_iterates rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := group_range M bounds "r8_group" valueCandidate8Loop 8
    "candidate_vbmm_2" (valueCandidate8Matrix rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [valueCandidate8_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean valueCandidate8_execution
end
end VeriTile.Triton.FP.TEMlaPair.Forward
