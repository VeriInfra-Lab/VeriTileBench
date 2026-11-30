import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.ReferenceTransport
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidateValueWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateValueWeights
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ValueDot64
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ValueDot79
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidateValueDots

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateRowWords (probability)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

private abbrev packedWord :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateValueWeights.word

private def causal (i : Nat) : Fin 128 := ⟨i % 128, Nat.mod_lt _ (by decide)⟩

def rowWord (i : Nat) : FP.Value .bf16 := CandidateValueWords.value (causal (i / 512))

private theorem packed_at (row : Nat) (lane : Fin 128) :
    packedWord (row * 128 + lane.val) = FP.cast .bf16 .ieeeValue (probability (causal row) lane.castSucc) := by
  let a := row * 128 + lane.val
  let sourceRow : Fin 128 := ⟨a / 128 % 128, Nat.mod_lt _ (by decide)⟩
  let sourceLane : Fin 129 := ⟨a % 128, (Nat.mod_lt a (by decide : 0 < 128)).trans (by decide)⟩
  change FP.cast .bf16 .ieeeValue (probability sourceRow sourceLane) = _
  have bound := lane.isLt
  have r : sourceRow = causal row := Fin.ext (by dsimp [sourceRow, causal, a]; omega)
  have c : sourceLane = lane.castSucc := Fin.ext (by dsimp [sourceLane, a]; omega)
  rw [r, c]

private abbrev latent (s : State Word) (r : RegionName) :=
  MemoryAs s r 131072 (fun _ => bf ScoreWitness.keyLatent)

private abbrev probabilityInput (s : State Word) (r : RegionName) :=
  MemoryAs s r 131072 (fun i => bf (packedWord i))

private theorem linear_read {s : State Word} {r : RegionName}
    (cells : ∀ i : TileIndex [1024, 512],
      s.mem r (i.1.val * 512 + i.2.1.val) = bf (CandidateValueWords.value (causal i.1.val))) :
    MemoryAs s r 524288 (fun i => bf (rowWord i)) := by
  intro i inside
  let j : TileIndex [1024, 512] :=
    (⟨i / 512, by omega⟩, ⟨i % 512, Nat.mod_lt _ (by decide)⟩, PUnit.unit)
  have located : j.1.val * 512 + j.2.1.val = i := by dsimp [j]; omega
  exact (congrArg (s.mem r) located).symm.trans (cells j)

private abbrev base := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev source := Kernels.candidate.surfaceBody


namespace First

open ValueDot64 (Axes prepare prepared prepare_mem work safePrepare safeWork)

private theorem injective_address (m n : Nat) (colsFit : n ≤ 512) :
    Function.Injective (fun i : TileIndex [m, n] => i.1.val * 512 + i.2.1.val) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  dsimp only at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private theorem at_word (rest : Algebra Word) (m n : Nat) (s : State Word) (axes : Axes m n s)
    (rowsFit : m ≤ 1024) (colsFit : n ≤ 512)
    (left : probabilityInput s "candidate_vto_copy_24") (right : latent s "candidate_vto_copy_19")
    (i : TileIndex [m, n]) :
    (work rest m n s axes).val.mem "candidate_vmm_4" (i.1.val * 512 + i.2.1.val) =
      bf (CandidateValueWords.value (causal i.1.val)) := by
  simp only [work]
  erw [State.scatter_readback "candidate_vmm_4" (fun j : TileIndex [m, n] => j.1.val * 512 + j.2.1.val)
    _ _ i (injective_address m n colsFit)]
  try dsimp only
  have hr : i.1.val < 1024 := i.1.isLt.trans_le rowsFit
  have hc : i.2.1.val < 512 := i.2.1.isLt.trans_le colsFit
  have a (lane : Fin 128) :
      (let j := i.1.val * 128 + lane.val
       (s.mem "candidate_vto_copy_24" (j / 16384 % 8 * 16384 + j / 128 % 128 * 128 + lane.val % 128)).read .bf16) =
        store16 (FP.cast .bf16 .ieeeValue (probability (causal i.1.val) lane.castSucc)) := by
    let j := i.1.val * 128 + lane.val
    have hl := lane.isLt
    change (s.mem "candidate_vto_copy_24" (j / 16384 % 8 * 16384 + j / 128 % 128 * 128 + lane.val % 128)).read .bf16 = _
    have located : j / 16384 % 8 * 16384 + j / 128 % 128 * 128 + lane.val % 128 = j := by
      dsimp [j]
      omega
    rw [located, left _ (by dsimp [j]; omega), read_bf]
    exact congrArg store16 (packed_at i.1.val lane)
  have b (lane : Fin 128) :
      (let j := lane.val * 512 + i.2.1.val
       (s.mem "candidate_vto_copy_19" (j / 512 % 128 * 512 + i.2.1.val % 512)).read .bf16) =
        store16 ScoreWitness.keyLatent := by
    let j := lane.val * 512 + i.2.1.val
    change (s.mem "candidate_vto_copy_19" (j / 512 % 128 * 512 + i.2.1.val % 512)).read .bf16 = _
    rw [right _ (by omega), read_bf]
  exact CandidateValueWords.dot_word rest _ _ i (causal i.1.val) a b

#axiomsClean at_word

attribute [local irreducible] prepare work in
private theorem observe (rest : Algebra Word) (m n : Nat) (s : State Word) (limits : RegionName → Nat)
    (rowsFit : m ≤ 1024) (colsFit : n ≤ 512)
    (left : probabilityInput s "candidate_vto_copy_24") (right : latent s "candidate_vto_copy_19")
    (readLeft : 131072 ≤ limits "candidate_vto_copy_24") (readRight : 131072 ≤ limits "candidate_vto_copy_19")
    (write : 524288 ≤ limits "candidate_vmm_4") :
    ∃ t, Trace (model rest) limits (ValueDot64.code m n).surfaceBody s t ∧
      ∀ i : TileIndex [m, n], t.mem "candidate_vmm_4" (i.1.val * 512 + i.2.1.val) =
        bf (CandidateValueWords.value (causal i.1.val)) := by
  let a := prepare rest m n s
  let axes := prepared rest m n s
  let t := work rest m n a.val axes
  have before : Trace (model rest) limits (ValueDot64.start m n) s a.val :=
    ⟨a.property, safePrepare rest m n s limits⟩
  have computed : Trace (model rest) limits (ValueDot64.body m n) a.val t.val :=
    ⟨t.property, safeWork rest m n a.val axes limits rowsFit colsFit readLeft readRight write⟩
  have same : a.val.mem = s.mem := prepare_mem rest m n s
  have leftAtAxes : probabilityInput a.val "candidate_vto_copy_24" := fun i inside =>
    (congrArg (fun f => f "candidate_vto_copy_24" i) same).trans (left i inside)
  have rightAtAxes : latent a.val "candidate_vto_copy_19" := fun i inside =>
    (congrArg (fun f => f "candidate_vto_copy_19" i) same).trans (right i inside)
  exact ⟨t.val, pin (before.concat computed) (ValueDot64.split m n).symm,
    at_word rest m n a.val axes rowsFit colsFit leftAtAxes rightAtAxes⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : probabilityInput s "candidate_vto_copy_28") (right : latent s "candidate_vto_copy_22") :
    ∃ t, Trace (model rest) ReferenceTransport.bounds ((source.drop 355).take 8) s t ∧
      MemoryAs t "candidate_vmm_4" 524288 (fun i => bf (rowWord i)) := by
  let names := CandidateSource.firstValueDotNames
  let b := ReferenceTransport.bounds
  let seed := relabel names.symm s
  obtain ⟨t, ran, cells⟩ := observe rest 1024 512 seed (sourceBounds names b) (Nat.le_refl _) (Nat.le_refl _)
    (source_memory (names := names) (by decide +kernel) left)
    (source_memory (names := names) (by decide +kernel) right)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have actual : Trace (model rest) (sourceBounds names b) ((base.drop 335).take 8) seed t :=
    pin ran ValueDot64.code_exact
  exact ⟨relabel names t, CandidateSource.firstValueDot.transfer_trace (model rest) b s t actual.ran actual.safe,
    target_memory (names := names) (by decide +kernel) (linear_read cells)⟩

#axiomsClean observe
#axiomsClean execute

end First

namespace Second

open ValueDot79 (Axes prepare prepared prepare_mem work safePrepare safeWork)

private theorem injective_address (m n : Nat) (colsFit : n ≤ 512) :
    Function.Injective (fun i : TileIndex [m, n] => i.1.val * 512 + i.2.1.val) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  dsimp only at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private theorem at_word (rest : Algebra Word) (m n : Nat) (s : State Word) (axes : Axes m n s)
    (rowsFit : m ≤ 1024) (colsFit : n ≤ 512)
    (left : probabilityInput s "candidate_vto_copy_29") (right : latent s "candidate_vto_copy_19")
    (i : TileIndex [m, n]) :
    (work rest m n s axes).val.mem "candidate_vmm_6" (i.1.val * 512 + i.2.1.val) =
      bf (CandidateValueWords.value (causal i.1.val)) := by
  simp only [work]
  erw [State.scatter_readback "candidate_vmm_6" (fun j : TileIndex [m, n] => j.1.val * 512 + j.2.1.val)
    _ _ i (injective_address m n colsFit)]
  try dsimp only
  have hr : i.1.val < 1024 := i.1.isLt.trans_le rowsFit
  have hc : i.2.1.val < 512 := i.2.1.isLt.trans_le colsFit
  have a (lane : Fin 128) :
      (let j := i.1.val * 128 + lane.val
       (s.mem "candidate_vto_copy_29" (j / 16384 % 8 * 16384 + j / 128 % 128 * 128 + lane.val % 128)).read .bf16) =
        store16 (FP.cast .bf16 .ieeeValue (probability (causal i.1.val) lane.castSucc)) := by
    let j := i.1.val * 128 + lane.val
    have hl := lane.isLt
    change (s.mem "candidate_vto_copy_29" (j / 16384 % 8 * 16384 + j / 128 % 128 * 128 + lane.val % 128)).read .bf16 = _
    have located : j / 16384 % 8 * 16384 + j / 128 % 128 * 128 + lane.val % 128 = j := by
      dsimp [j]
      omega
    rw [located, left _ (by dsimp [j]; omega), read_bf]
    exact congrArg store16 (packed_at i.1.val lane)
  have b (lane : Fin 128) :
      (let j := lane.val * 512 + i.2.1.val
       (s.mem "candidate_vto_copy_19" (j / 512 % 128 * 512 + i.2.1.val % 512 + 65536)).read .bf16) =
        store16 ScoreWitness.keyLatent := by
    let j := lane.val * 512 + i.2.1.val
    change (s.mem "candidate_vto_copy_19" (j / 512 % 128 * 512 + i.2.1.val % 512 + 65536)).read .bf16 = _
    rw [right _ (by omega), read_bf]
  exact CandidateValueWords.dot_word rest _ _ i (causal i.1.val) a b

#axiomsClean at_word

attribute [local irreducible] prepare work in
private theorem observe (rest : Algebra Word) (m n : Nat) (s : State Word) (limits : RegionName → Nat)
    (rowsFit : m ≤ 1024) (colsFit : n ≤ 512)
    (left : probabilityInput s "candidate_vto_copy_29") (right : latent s "candidate_vto_copy_19")
    (readLeft : 131072 ≤ limits "candidate_vto_copy_29") (readRight : 131072 ≤ limits "candidate_vto_copy_19")
    (write : 524288 ≤ limits "candidate_vmm_6") :
    ∃ t, Trace (model rest) limits (ValueDot79.code m n).surfaceBody s t ∧
      ∀ i : TileIndex [m, n], t.mem "candidate_vmm_6" (i.1.val * 512 + i.2.1.val) =
        bf (CandidateValueWords.value (causal i.1.val)) := by
  let a := prepare rest m n s
  let axes := prepared rest m n s
  let t := work rest m n a.val axes
  have before : Trace (model rest) limits (ValueDot79.start m n) s a.val :=
    ⟨a.property, safePrepare rest m n s limits⟩
  have computed : Trace (model rest) limits (ValueDot79.body m n) a.val t.val :=
    ⟨t.property, safeWork rest m n a.val axes limits rowsFit colsFit readLeft readRight write⟩
  have same : a.val.mem = s.mem := prepare_mem rest m n s
  have leftAtAxes : probabilityInput a.val "candidate_vto_copy_29" := fun i inside =>
    (congrArg (fun f => f "candidate_vto_copy_29" i) same).trans (left i inside)
  have rightAtAxes : latent a.val "candidate_vto_copy_19" := fun i inside =>
    (congrArg (fun f => f "candidate_vto_copy_19" i) same).trans (right i inside)
  exact ⟨t.val, pin (before.concat computed) (ValueDot79.split m n).symm,
    at_word rest m n a.val axes rowsFit colsFit leftAtAxes rightAtAxes⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : probabilityInput s "candidate_vto_copy_34") (right : latent s "candidate_vto_copy_22") :
    ∃ t, Trace (model rest) ReferenceTransport.bounds ((source.drop 459).take 8) s t ∧
      MemoryAs t "candidate_vmm_6" 524288 (fun i => bf (rowWord i)) := by
  let names := CandidateSource.secondValueDotNames
  let b := ReferenceTransport.bounds
  let seed := relabel names.symm s
  obtain ⟨t, ran, cells⟩ := observe rest 1024 512 seed (sourceBounds names b) (Nat.le_refl _) (Nat.le_refl _)
    (source_memory (names := names) (by decide +kernel) left)
    (source_memory (names := names) (by decide +kernel) right)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have actual : Trace (model rest) (sourceBounds names b) ((base.drop 418).take 8) seed t :=
    pin ran ValueDot79.code_exact
  exact ⟨relabel names t, CandidateSource.secondValueDot.transfer_trace (model rest) b s t actual.ran actual.safe,
    target_memory (names := names) (by decide +kernel) (linear_read cells)⟩

#axiomsClean observe
#axiomsClean execute

end Second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidateValueDots
