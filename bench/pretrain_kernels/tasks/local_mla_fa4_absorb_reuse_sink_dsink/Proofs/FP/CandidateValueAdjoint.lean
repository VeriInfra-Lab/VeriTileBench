import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.ReferenceTransport
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.HeadOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidateValueAdjoint

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open HeadOutput (Axes prepare prepared safePrepare work safeWork stableAxes value_head_off_first_lane)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 19000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

private def address {m n : Nat} (g : Nat) (i : TileIndex [m, n]) :=
  g * 32768 + i.1.val * 128 + i.2.1.val

private theorem injective_address (m n g : Nat) (columns : n ≤ 128) :
    Function.Injective (@address m n g) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private abbrev weights (s : State Word) :=
  MemoryAs s "candidate_vto_copy_5" 1048576 (fun j =>
    bf (if j / 512 % 256 = 0 ∧ j % 512 = 0 then ScoreWitness.keyWeight else plus16))

private abbrev ZeroProducts (words : Nat → FP.Value .bf16) :=
  ∀ i < 1048576,
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (words i)) (FP.cast .fp32 .ieeeValue plus16) = zero32

private theorem words (rest : Algebra Word) (m n : Nat) (s : State Word)
    (g : Fin 8) (axes : Axes m n s) (rowsFit : m ≤ 256) (colsFit : n ≤ 128)
    (value : Nat → FP.Value .bf16) (zero : ZeroProducts value)
    (left : MemoryAs s "candidate_vcat_2" 1048576 (fun i => bf (value i)))
    (right : weights s) (i : TileIndex [m, n]) :
    (work rest m n s g.val axes).val.mem "candidate_vbmm_3" (address g.val i) = bf plus16 := by
  simp only [work]
  erw [State.scatter_readback "candidate_vbmm_3" (address g.val) _ _ i (injective_address m n g.val colsFit)]
  try dsimp only
  have gh := g.isLt
  have rh : i.1.val < 256 := i.1.isLt.trans_le rowsFit
  have ch : i.2.1.val < 128 := i.2.1.isLt.trans_le colsFit
  let position (l : Fin 512) := i.1.val * 4096 + g.val * 512 + l.val
  have inside (l : Fin 512) : position l < 1048576 := by
    have lh := l.isLt
    dsimp [position]
    omega
  have lhs (l : Fin 512) :
      (let x := g.val % 8 * 131072 + i.1.val * 512 + l.val
       (s.mem "candidate_vcat_2" (x / 512 % 256 * 4096 + x / 131072 % 8 * 512 + x % 512)).read .bf16) =
        store16 (value (position l)) := by
    let x := g.val % 8 * 131072 + i.1.val * 512 + l.val
    have lh := l.isLt
    change (s.mem "candidate_vcat_2" (x / 512 % 256 * 4096 + x / 131072 % 8 * 512 + x % 512)).read .bf16 = _
    have located : x / 512 % 256 * 4096 + x / 131072 % 8 * 512 + x % 512 = position l := by
      dsimp [x, position]
      omega
    rw [located, left _ (inside l), read_bf]
  have rhs (l : Fin 512) :
      (let x := g.val % 8 * 65536 + l.val * 128 + i.2.1.val
       (s.mem "candidate_vto_copy_5" (x / 65536 % 8 * 131072 + x % 128 * 512 + x / 128 % 512 + 65536)).read .bf16) =
        store16 plus16 := by
    let x := g.val % 8 * 65536 + l.val * 128 + i.2.1.val
    have lh := l.isLt
    change (s.mem "candidate_vto_copy_5" (x / 65536 % 8 * 131072 + x % 128 * 512 + x / 128 % 512 + 65536)).read .bf16 = _
    have located : x / 65536 % 8 * 131072 + x % 128 * 512 + x / 128 % 512 + 65536 =
        g.val * 131072 + i.2.1.val * 512 + l.val + 65536 := by dsimp [x]; omega
    rw [located, right _ (by omega), read_bf]
    have off := value_head_off_first_lane g.val i.2.1.val l.val ch lh
    simp [off]
  apply zero_result rest
  intro l
  rw [lhs l, rhs l]
  exact zero _ (inside l)

private theorem frame (rest : Algebra Word) (m n : Nat) (s : State Word)
    (g : Nat) (axes : Axes m n s) (r : RegionName) (i : Nat)
    (outside : r ≠ "candidate_vbmm_3" ∨ ∀ j : TileIndex [m, n], i ≠ address g j) :
    (work rest m n s g axes).val.mem r i = s.mem r i := by
  simp only [work]
  exact State.scatter_frame "candidate_vbmm_3" (address g) _ _ r i
    (outside.imp_right (fun h j _ => h j)) _

#axiomsClean words
#axiomsClean frame

private structure Progress (s : State Word) (g : Nat) (t : State Word) : Prop where
  axes : Axes 256 128 t
  output : MemoryAs t "candidate_vbmm_3" (g * 32768) (fun _ => bf plus16)
  frame : ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vbmm_3" → t.mem r i = s.mem r i

attribute [local irreducible] work in
private theorem advance (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (value : Nat → FP.Value .bf16) (zero : ZeroProducts value)
    (left : MemoryAs s "candidate_vcat_2" 1048576 (fun i => bf (value i))) (right : weights s)
    (readLeft : 1048576 ≤ b "candidate_vcat_2") (readRight : 1048576 ≤ b "candidate_vto_copy_5")
    (write : 262144 ≤ b "candidate_vbmm_3")
    (g : Nat) (p : State Word) (live : g < 8) (known : Progress s g p) :
    ∃ t, Trace (model rest) b (HeadOutput.body 256 128) (p.setReg "r81_group" .nat [] (fun _ => g)) t ∧
      Progress s (g + 1) t := by
  let t := work rest 256 128 p g known.axes
  have ran : Trace (model rest) b (HeadOutput.body 256 128) (p.setReg "r81_group" .nat [] (fun _ => g)) t.val :=
    ⟨t.property, safeWork rest 256 128 p g known.axes b
      (Nat.le_refl _) (Nat.le_refl _) live readLeft readRight write⟩
  have readValues : MemoryAs p "candidate_vcat_2" 1048576 (fun i => bf (value i)) := fun i valid =>
    (known.frame "candidate_vcat_2" i (by decide)).trans (left i valid)
  have readWeights : weights p := fun i valid =>
    (known.frame "candidate_vto_copy_5" i (by decide)).trans (right i valid)
  refine ⟨t.val, ran, stableAxes rest 256 128 p g known.axes, ?_, ?_⟩
  · intro i valid
    by_cases earlier : i < g * 32768
    · have outside (j : TileIndex [256, 128]) : i ≠ address g j := by unfold address; omega
      exact (frame rest 256 128 p g known.axes "candidate_vbmm_3" i (Or.inr outside)).trans (known.output i earlier)
    · let cell : TileIndex [256, 128] :=
        (⟨(i - g * 32768) / 128, by omega⟩, ⟨i % 128, Nat.mod_lt _ (by decide)⟩, PUnit.unit)
      have located : address g cell = i := by dsimp [address, cell]; omega
      exact (congrArg (t.val.mem "candidate_vbmm_3") located).symm.trans
        (words rest 256 128 p ⟨g, live⟩ known.axes (Nat.le_refl _) (Nat.le_refl _)
          value zero readValues readWeights cell)
  · intro r i away
    exact (frame rest 256 128 p g known.axes r i (Or.inl away)).trans (known.frame r i away)

private abbrev source := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody

attribute [local irreducible] prepare work in
private theorem execute_source (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (value : Nat → FP.Value .bf16) (zero : ZeroProducts value)
    (left : MemoryAs s "candidate_vcat_2" 1048576 (fun i => bf (value i))) (right : weights s)
    (readLeft : 1048576 ≤ b "candidate_vcat_2") (readRight : 1048576 ≤ b "candidate_vto_copy_5")
    (write : 262144 ≤ b "candidate_vbmm_3") :
    ∃ t, Trace (model rest) b ((source.drop 431).take 4) s t ∧
      MemoryAs t "candidate_vbmm_3" 262144 (fun _ => bf plus16) := by
  let a := prepare rest 256 128 s
  have before : Trace (model rest) b (HeadOutput.start 256 128) s a.val :=
    ⟨a.property, safePrepare rest 256 128 s b⟩
  have same : a.val.mem = s.mem := by unfold a prepare; rfl
  have ready : Progress s 0 a.val := by
    refine ⟨prepared rest 256 128 s, ?_, fun r i _ => congrFun (congrFun same r) i⟩
    intro i valid
    omega
  obtain ⟨t, loop, result⟩ := indexed_loop (model rest) b "r81_group" 8 (HeadOutput.body 256 128)
    (Progress s) a.val ready (advance rest b s value zero left right readLeft readRight write)
  exact ⟨t, pin (before.concat loop) ((HeadOutput.split 256 128).symm.trans HeadOutput.code_exact), result.output⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (value : Nat → FP.Value .bf16)
    (zero : ZeroProducts value)
    (left : MemoryAs s "candidate_vcat_4" 1048576 (fun i => bf (value i))) (right : weights s) :
    ∃ t, Trace (model rest) ReferenceTransport.bounds ((Kernels.candidate.surfaceBody.drop 488).take 4) s t ∧
      MemoryAs t "candidate_vbmm_3" 262144 (fun _ => bf plus16) := by
  let names := CandidateSource.valueAdjointNames
  let b := ReferenceTransport.bounds
  obtain ⟨t, ran, out⟩ := execute_source rest (sourceBounds names b) (relabel names.symm s) value zero
    (source_memory (names := names) (by decide +kernel) left)
    (source_memory (names := names) (by decide +kernel) right)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨relabel names t, CandidateSource.valueAdjoint.transfer_trace (model rest) b s t ran.ran ran.safe,
    target_memory (names := names) (by decide +kernel) out⟩

#axiomsClean advance
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidateValueAdjoint
