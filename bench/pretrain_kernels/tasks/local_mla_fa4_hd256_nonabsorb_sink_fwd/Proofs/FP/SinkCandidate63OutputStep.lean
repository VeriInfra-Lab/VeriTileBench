import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OutputHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate63OutputWords

namespace VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

theorem outputFrameCandidate63 {rows cols : Nat} (rest : Algebra Word)  (s : State Word) (g : Nat)
    (axes : AxesCandidate63 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_3" ∨ ∀ i : TileIndex [rows,cols], off≠outputAddressCandidate63 g i) :
    (workCandidate63 rest  rows cols s g axes).val.mem r off=s.mem r off := by
  simp only [workCandidate63]
  exact State.scatter_frame "candidate_vbmm_3" (outputAddressCandidate63 g) _ _ r off
    (outside.imp_right fun h i _ => h i) _

structure OutputProgressCandidate63 (s : State Word) (g : Nat) (a : State Word) : Prop where
  axes : AxesCandidate63 128 256 a
  observed : WideFirstHeadRows a "candidate_vbmm_3" g (fun _=>bf plus16)
  frame : ∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_3" ∨ 262144≤off → a.mem r off=s.mem r off

attribute [local irreducible] prepareCandidate63 workCandidate63 in
theorem runOutputCandidate63 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (left : FirstHeadRows s "candidate_vto_copy_25" 8 (fun j=>bf (weight16 j))) (right : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (readLeft :  131072≤b "candidate_vto_copy_25") (readRight : 524288≤b "candidate_vbmm_1") (write : 262144≤b "candidate_vbmm_3") :
    ∃ t, Trace (projectionModel rest) b ((VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 346).take 4) s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_3" ∨ 262144≤off → t.mem r off=s.mem r off) ∧
      WideFirstHeadRows t "candidate_vbmm_3" 8 (fun _=>bf plus16) := by
  let a := prepareCandidate63 rest 128 256 s
  have firstRun : Trace (projectionModel rest) b (startCandidate63 128 256) s a.val :=
    ⟨a.property,safePrepareCandidate63 rest 128 256 s b⟩
  have same : a.val.mem=s.mem := by unfold a prepareCandidate63; rfl
  have ready : OutputProgressCandidate63 s 0 a.val :=
    ⟨preparedCandidate63 rest 128 256 s,(fun idx => Fin.elim0 idx),fun r off _=>congrFun (congrFun same r) off⟩
  have advance (g : Nat) (p : State Word) (live : g<8) (known : OutputProgressCandidate63 s g p) :
      ∃ t, Trace (projectionModel rest) b (bodyCandidate63 128 256) (p.setReg "r67_group" .nat [] (fun _=>g)) t ∧
        OutputProgressCandidate63 s (g+1) t := by
    let t := workCandidate63 rest 128 256 p g known.axes
    have wrote : Trace (projectionModel rest) b (bodyCandidate63 128 256) (p.setReg "r67_group" .nat [] (fun _=>g)) t.val :=
      ⟨t.property,safeWorkCandidate63 rest 128 256 p g known.axes b (by decide) (by decide) live readLeft readRight write⟩
    have pLeft := heads_preserve known.frame (by decide : ("candidate_vto_copy_25" : RegionName) ≠ "candidate_vbmm_3") left
    have pRight := memory_preserve known.frame (by decide : ("candidate_vbmm_1" : RegionName) ≠ "candidate_vbmm_3") right
    refine ⟨t.val,wrote,stableAxesCandidate63 rest 128 256 p g known.axes,?_,?_⟩
    · intro bank j
      have assigned := bank.isLt
      by_cases earlier : bank.val<g
      · have away (i : TileIndex [128,256]) : bank.val*32768+j.val≠outputAddressCandidate63 g i := by
          have bj := j.isLt
          unfold outputAddressCandidate63
          omega
        exact (outputFrameCandidate63 rest p g known.axes "candidate_vbmm_3" _ (Or.inr away)).trans
          (known.observed ⟨bank.val,earlier⟩ j)
      · let i : TileIndex [128,256] := (0,j,PUnit.unit)
        have loc : outputAddressCandidate63 g i=bank.val*32768+j.val := by
          have h : bank.val=g := by omega
          change g*32768+(0 : Nat)*256+j.val=bank.val*32768+j.val
          simp only [h,Nat.zero_mul,Nat.add_zero]
        rw [←loc]
        exact outputWordsCandidate63 rest 128 256 p g known.axes (by decide) (by decide) pLeft pRight i live rfl
    · intro r off outside
      have away : r≠"candidate_vbmm_3" ∨ ∀ i : TileIndex [128,256], off≠outputAddressCandidate63 g i := by
        refine outside.imp_right (fun far i => ?_)
        unfold outputAddressCandidate63
        have h1 := i.1.isLt
        have h2 := i.2.1.isLt
        omega
      exact (outputFrameCandidate63 rest p g known.axes r off away).trans (known.frame r off outside)
  obtain ⟨t,remainder,finish⟩ := indexed_loop (projectionModel rest) b "r67_group" 8
    (bodyCandidate63 128 256) (OutputProgressCandidate63 s) a.val ready advance
  rw [←widthCandidate63_exact,splitCandidate63]
  exact ⟨t,firstRun.concat remainder,finish.frame,finish.observed⟩

#axiomsClean runOutputCandidate63
end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
