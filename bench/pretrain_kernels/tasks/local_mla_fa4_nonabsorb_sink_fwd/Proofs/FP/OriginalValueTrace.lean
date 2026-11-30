import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.OriginalValueWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkValueOutput
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionModel projectionRest)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

theorem outputFrameOriginal60 {rows cols : Nat} (rest : Algebra Word)  (s : State Word) (g : Nat)
    (axes : AxesOriginal60 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm_1" ∨ ∀ i : TileIndex [rows,cols], off≠outputAddressOriginal60 g i) :
    (workOriginal60 rest  rows cols s g axes).val.mem r off=s.mem r off := by
  simp only [workOriginal60]
  exact State.scatter_frame "vbmm_1" (outputAddressOriginal60 g) _ _ r off
    (outside.imp_right fun h i _ => h i) _

structure OutputProgressOriginal60 (s : State Word) (g : Nat) (a : State Word) : Prop where
  axes : AxesOriginal60 128 128 a
  observed : MemoryAs a "vbmm_1" (g*16384) (fun _=>bf nan16)
  frame : ∀ (r : RegionName) (off : Nat), r≠"vbmm_1" ∨ 262144≤off → a.mem r off=s.mem r off

attribute [local irreducible] prepareOriginal60 workOriginal60 in
theorem runOutputOriginal60 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (left : MemoryAs s "vto_copy_23" 264192 (fun _=>bf nan16)) (right : MemoryAs s "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (readLeft :  264192≤b "vto_copy_23") (readRight : 524288≤b "vmm_3") (write : 262144≤b "vbmm_1") :
    ∃ t, Trace (projectionModel rest) b (StageSources.originalStages[63]!) s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"vbmm_1" ∨ 262144≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "vbmm_1" 262144 (fun _=>bf nan16) := by
  let a := prepareOriginal60 rest 128 128 s
  have firstRun : Trace (projectionModel rest) b (startOriginal60 128 128) s a.val :=
    ⟨a.property,safePrepareOriginal60 rest 128 128 s b⟩
  have same : a.val.mem=s.mem := by unfold a prepareOriginal60; rfl
  have ready : OutputProgressOriginal60 s 0 a.val :=
    ⟨preparedOriginal60 rest 128 128 s,(fun _ h => False.elim (Nat.not_lt_zero _ h)),fun r off _=>congrFun (congrFun same r) off⟩
  have advance (g : Nat) (p : State Word) (live : g<16) (known : OutputProgressOriginal60 s g p) :
      ∃ t, Trace (projectionModel rest) b (bodyOriginal60 128 128) (p.setReg "r63_group" .nat [] (fun _=>g)) t ∧
        OutputProgressOriginal60 s (g+1) t := by
    let t := workOriginal60 rest 128 128 p g known.axes
    have wrote : Trace (projectionModel rest) b (bodyOriginal60 128 128) (p.setReg "r63_group" .nat [] (fun _=>g)) t.val :=
      ⟨t.property,safeWorkOriginal60 rest 128 128 p g known.axes b (by decide) (by decide) live readLeft readRight write⟩
    have pLeft := memory_preserve known.frame (by decide : ("vto_copy_23" : RegionName) ≠ "vbmm_1") left
    have pRight := memory_preserve known.frame (by decide : ("vmm_3" : RegionName) ≠ "vbmm_1") right
    refine ⟨t.val,wrote,stableAxesOriginal60 rest 128 128 p g known.axes,?_,?_⟩
    · intro ofst within
      by_cases earlier : ofst<g*16384
      · have away (i : TileIndex [128,128]) : ofst≠outputAddressOriginal60 g i := by
          unfold outputAddressOriginal60
          omega
        exact (outputFrameOriginal60 rest p g known.axes "vbmm_1" ofst (Or.inr away)).trans (known.observed ofst earlier)
      · let localOff := ofst-g*16384
        have bounds : localOff<16384 := by unfold localOff; omega
        let i := VeriTile.Triton.FP.DenseTile.matrixIndex 128 128 localOff bounds
        have linear : i.1.val*128+i.2.1.val=localOff := by
          simpa only [i,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
            using VeriTile.Triton.FP.DenseTile.matrixIndex_offset 128 128 localOff bounds
        have loc : outputAddressOriginal60 g i=ofst := by
          unfold outputAddressOriginal60
          unfold localOff at linear
          omega
        rw [←loc]
        exact outputWordsOriginal60 rest 128 128 p g known.axes (by decide) (by decide) pLeft pRight i
    · intro r off outside
      have away : r≠"vbmm_1" ∨ ∀ i : TileIndex [128,128], off≠outputAddressOriginal60 g i := by
        refine outside.imp_right (fun far i => ?_)
        unfold outputAddressOriginal60
        have h1 := i.1.isLt
        have h2 := i.2.1.isLt
        omega
      exact (outputFrameOriginal60 rest p g known.axes r off away).trans (known.frame r off outside)
  obtain ⟨t,remainder,finish⟩ := indexed_loop (projectionModel rest) b "r63_group" 16
    (bodyOriginal60 128 128) (OutputProgressOriginal60 s) a.val ready advance
  rw [←widthOriginal60_exact,splitOriginal60]
  exact ⟨t,firstRun.concat remainder,finish.frame,finish.observed⟩

#axiomsClean runOutputOriginal60
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkValueOutput
