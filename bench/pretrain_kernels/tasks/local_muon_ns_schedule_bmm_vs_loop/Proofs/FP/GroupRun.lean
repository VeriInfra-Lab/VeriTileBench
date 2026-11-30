import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.GroupMomentum

namespace VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.GroupAgreement

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 18500000

private theorem read_preserved_bf16 (new intermediate previous : Cell Carrier)
    (copied : new = Cell.mk .bf16 (intermediate.read .bf16))
    (preserved : intermediate = previous) :
    new.read .bf16 = previous.read .bf16 := by
  rw [copied,Cell.read_same,preserved]

private theorem join_momentum (M : Algebra Carrier) (limits : RegionName → Nat) (g : Fin 4)
    (s t b : State Carrier) (parameters : LiveParameters g s t)
    (left : ∃ a, Trace M limits (MomentumBlocks.originalCode g) s a ∧
      Frames (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.originalWrites g) s a ∧ VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.ZeroAfter M g a ∧
      ∀ i < 32768, a.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.LaterMomentum.input g) i =
        b.mem "candidate_vlerp_1" (g.val * 32768 + i))
    (right : Trace M limits MomentumBlocks.candidateCode t b ∧ Frames VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.candidateWrites t b) :
    ∃ a b,
      Trace M limits (MomentumBlocks.originalCode g) s a ∧
      Trace M limits MomentumBlocks.candidateCode t b ∧
      Frames (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.originalWrites g) s a ∧ Frames VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.candidateWrites t b ∧
      VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.ZeroAfter M g a ∧
      LiveParameters g a b ∧
      (∀ i < 32768, a.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.NormalizeBlocks.input g) i =
        b.mem "candidate_vlerp_1" (g.val * 32768 + i)) := by
  obtain ⟨a, oldTrace, oldFrame, zero, input⟩ := left
  obtain ⟨newTrace, newFrame⟩ := right
  have live : LiveParameters g a b := by
    intro i remaining
    have old : a.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.previous g) i.val =
        s.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.previous g) i.val :=
      oldFrame _ _ (name_outside _ (momentum_parameter_kept g))
    have new : b.mem "parameter0" i.val = t.mem "parameter0" i.val :=
      newFrame _ _ (name_outside _ candidate_momentum_parameter_kept)
    exact (congrArg (fun c : Cell Carrier => c.read .bf16) old).trans
      ((parameters i remaining).trans (congrArg (fun c : Cell Carrier => c.read .bf16) new).symm)
  have normalized (i : Nat) (inside : i < 32768) :
      a.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.NormalizeBlocks.input g) i =
        b.mem "candidate_vlerp_1" (g.val * 32768 + i) :=
    (congrArg (fun r => a.mem r i) (normalized_input g).symm).trans (input i inside)
  exact ⟨a, b, oldTrace, newTrace, oldFrame, newFrame, zero, live, normalized⟩

#axiomsClean join_momentum

attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.candidateResultAt in
private theorem momentum_pair (rest : Algebra Carrier) (limits : RegionName → Nat) (g : Fin 4)
    (fits : Bounds limits) (s t : State Carrier)
    (parameters : LiveParameters g s t)
    (gradients : ∀ i < 131072, s.mem "input0" i = t.mem "input0" i)
    (seedZeros : g.val ≠ 0 → ∀ i : Fin 131072, g.val ≤ i.val / 32768 →
      (s.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.LaterMomentum.previous g) i.val).read .bf16 = VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.zeroWord (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalGram.model rest)) :
    ∃ a b,
      Trace (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalGram.model rest) limits (MomentumBlocks.originalCode g) s a ∧
      Trace (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalGram.model rest) limits MomentumBlocks.candidateCode t b ∧
      Frames (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.originalWrites g) s a ∧ Frames VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.candidateWrites t b ∧
      VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.ZeroAfter (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalGram.model rest) g a ∧
      LiveParameters g a b ∧
      (∀ i < 32768, a.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.NormalizeBlocks.input g) i =
        b.mem "candidate_vlerp_1" (g.val * 32768 + i)) := by
  let M := VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalGram.model rest
  exact join_momentum M limits g s t (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.candidateResultAt M 131072 t) parameters
    (original_momentum rest limits g fits s t gradients seedZeros)
    (MomentumBlocks.candidate_trace M limits t (fits.momentum g).gradientFits fits.candidateMomentum
      fits.candidateNorm.inputFits)

#axiomsClean momentum_pair

theorem group_run (rest : Algebra Carrier) (limits : RegionName → Nat) (g : Fin 4)
    (fits : Bounds limits) (s t : State Carrier)
    (parameters : LiveParameters g s t)
    (gradients : ∀ i < 131072, s.mem "input0" i = t.mem "input0" i)
    (seedZeros : g.val ≠ 0 → ∀ i : Fin 131072, g.val ≤ i.val / 32768 →
      (s.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.LaterMomentum.previous g) i.val).read .bf16 = VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.zeroWord (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalGram.model rest)) :
    ∃ left right,
      Trace (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalGram.model rest) limits (originalCode g) s left ∧
      Trace (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalGram.model rest) limits candidateCode t right ∧
      Frames (originalWrites g) s left ∧ Frames candidateWrites t right ∧
      VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.ZeroAfter (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalGram.model rest) g left ∧
      (∀ i : Fin 32768,
        left.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.result g) (g.val * 32768 + i.val) =
          right.mem "candidate_vadd" (g.val * 32768 + i.val)) ∧
      (∀ i : Fin 131072, i.val / 32768 ≠ g.val →
        (left.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.result g) i.val).read .bf16 =
          (s.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.previous g) i.val).read .bf16) := by
  obtain ⟨u,v,oldStart,newStart,oldStartFrame,newStartFrame,zeroAfter,coefficients,updated⟩ :=
    momentum_pair rest limits g fits s t parameters gradients seedZeros
  obtain ⟨left,right,ranOld,ranNew,frameOld,frameNew,written,others⟩ :=
    group_tail rest limits g fits u v coefficients updated
  refine ⟨left,right,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold originalCode
    exact oldStart.concat ranOld
  · unfold candidateCode
    exact newStart.concat ranNew
  · unfold originalWrites
    exact oldStartFrame.append frameOld
  · unfold candidateWrites
    exact newStartFrame.append frameNew
  · intro i after
    rw [frameOld _ _ (name_outside _ (momentum_zero_kept g))]
    exact zeroAfter i after
  · exact written
  · intro i other
    have before : u.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.previous g) i.val =
        s.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.previous g) i.val :=
      oldStartFrame _ _ (name_outside _ (momentum_parameter_kept g))
    exact read_preserved_bf16 (left.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.result g) i.val)
      (u.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.previous g) i.val)
      (s.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.previous g) i.val) (others i other) before

#axiomsClean group_run

end
end VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.GroupAgreement
