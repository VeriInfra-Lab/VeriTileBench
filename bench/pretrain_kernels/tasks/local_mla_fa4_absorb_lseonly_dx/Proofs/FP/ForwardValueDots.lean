import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.ForwardProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.ForwardValueWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ValueDot64
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ValueDot79

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.ForwardValueDots

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model read_bf witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open local_mla_fa4_absorb_dx.CandidateScores (backend argument)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ForwardValueWords (rowWord weight)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 11500000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] local_triton_router_cast.SourceGraph.Graph.values

private abbrev bounds := local_mla_fa4_absorb_fwd.WitnessInput.bounds
private abbrev body := local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev machine (rest : Algebra Word) := witnessRest (withKeyWidth (argument rest))

def offset : Sequence → Nat
  | .first => 335
  | .second => 418

def output : Sequence → RegionName
  | .first => "candidate_vmm_4"
  | .second => "candidate_vmm_6"

def causal (row : Nat) : Fin 128 := ⟨row % 128, Nat.mod_lt _ (by decide)⟩

abbrev Result (s : State Word) (seq : Sequence) :=
  MemoryAs s (output seq) 524288 (fun i => bf (rowWord (causal (i / 512))))

private abbrev XY (m n : Nat) := TileIndex [m,n]
private def addr {m n : Nat} (i : XY m n) := i.1.val * 512 + i.2.1.val

private theorem injective_addr (m n : Nat) (fit : n ≤ 512) : Function.Injective (@addr m n) := by
  intro a b same
  have ha := a.2.1.isLt
  have hb := b.2.1.isLt
  unfold addr at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private theorem mask_weight (s : State Word) (seq : Sequence) (row : Nat) (lane : Fin 128)
    (known : ForwardProbabilities.Weights seq s) :
    (s.mem (ForwardProbabilities.port seq)
      ((row*128+lane.val)/16384%8*16384+(row*128+lane.val)/128%128*128+lane.val%128)).read .bf16 =
        store16 (weight (causal row) lane) := by
  let i := (row*128+lane.val)/16384%8*16384+(row*128+lane.val)/128%128*128+lane.val%128
  have live : i < 131072 := by dsimp only [i]; omega
  have sameRow : i / 128 % 128 = row % 128 := by dsimp only [i]; have h := lane.isLt; omega
  have sameLane : i % 128 = lane.val := by dsimp only [i]; have h := lane.isLt; omega
  change (s.mem (ForwardProbabilities.port seq) i).read .bf16 = _
  rw [known i live, read_bf]
  have rowExact : (⟨i / 128 % 128, Nat.mod_lt _ (by decide)⟩ : Fin 128) = causal row :=
    Fin.ext sameRow
  have laneExact : (⟨i % 128, (Nat.mod_lt i (by decide : 0 < 128)).trans (by decide)⟩ : Fin 129) =
      lane.castSucc := Fin.ext sameLane
  change store16 (FP.cast .bf16 .ieeeValue
    (local_mla_fa4_absorb_sink_dsink.CandidateRowWords.probability
      ⟨i / 128 % 128, Nat.mod_lt _ (by decide)⟩
      ⟨i % 128, (Nat.mod_lt i (by decide : 0 < 128)).trans (by decide)⟩)) = _
  rw [rowExact, laneExact]
  rfl

private theorem latent_word (s : State Word) (col lane shift : Nat) (fits : shift ≤ 65536)
    (known : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf keyLatent)) :
    (s.mem "candidate_vto_copy_19" ((lane*512+col)/512%128*512+col%512+shift)).read .bf16 =
      store16 keyLatent := by
  rw [known _ (by omega), read_bf]

private theorem first_word (rest : Algebra Word) (m n : Nat) (s : State Word)
    (axes : ValueDot64.Axes m n s) (fits : n ≤ 512)
    (weights : ForwardProbabilities.Weights .first s)
    (latent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf keyLatent))
    (i : XY m n) :
    (ValueDot64.work (machine rest) m n s axes).val.mem "candidate_vmm_4" (addr i) =
      bf (rowWord (causal i.1.val)) := by
  simp only [ValueDot64.work]
  erw [State.scatter_readback "candidate_vmm_4" addr _ _ i (injective_addr m n fits)]
  let left : Values Word .bf16 [m,128] := fun j =>
    let off := j.1.val * 128 + j.2.1.val
    (s.mem "candidate_vto_copy_24" (off / 16384 % 8 * 16384 + off / 128 % 128 * 128 + j.2.1.val % 128)).read .bf16
  let right : Values Word .bf16 [128,n] := fun j =>
    let off := j.1.val * 512 + j.2.1.val
    (s.mem "candidate_vto_copy_19" (off / 512 % 128 * 512 + j.2.1.val % 512)).read .bf16
  exact ForwardValueWords.dot (machine rest) (causal i.1.val) left right i
    (fun lane => mask_weight s .first i.1.val lane weights)
    (fun lane => by
      simpa only [right, Nat.add_zero] using latent_word s i.2.1.val lane.val 0 (by decide) latent)

attribute [local irreducible] ValueDot64.work in
private theorem first_at (rest : Algebra Word) (m : Nat) (s : State Word)
    (axes : ValueDot64.Axes m 512 s) (weights : ForwardProbabilities.Weights .first s)
    (latent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf keyLatent)) :
    MemoryAs (ValueDot64.work (machine rest) m 512 s axes).val "candidate_vmm_4" (m * 512)
      (fun off => bf (rowWord (causal (off / 512)))) := by
  intro index live
  let i := FP.DenseTile.matrixIndex m 512 index live
  have location : addr i = index := by
    simpa only [addr, i, TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero, Nat.zero_add]
      using FP.DenseTile.matrixIndex_offset m 512 index live
  have word := first_word rest m 512 s axes (Nat.le_refl _) weights latent i
  exact (congrArg ((ValueDot64.work (machine rest) m 512 s axes).val.mem "candidate_vmm_4") location.symm).trans word

attribute [local irreducible] ValueDot64.prepare ValueDot64.work in
theorem first (rest : Algebra Word) (s : State Word)
    (weights : ForwardProbabilities.Weights .first s)
    (latent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf keyLatent)) :
    ∃ t, Trace (backend rest) bounds ((body.drop (offset .first)).take 8) s t ∧ Result t .first := by
  let M := machine rest
  let a := ValueDot64.prepare M 1024 512 s
  let axes := ValueDot64.prepared M 1024 512 s
  let t := ValueDot64.work M 1024 512 a.val axes
  have pre : Trace (model M) bounds (ValueDot64.start 1024 512) s a.val :=
    ⟨a.property, ValueDot64.safePrepare M 1024 512 s bounds⟩
  have run : Trace (model M) bounds (ValueDot64.body 1024 512) a.val t.val :=
    ⟨t.property, ValueDot64.safeWork M 1024 512 a.val axes bounds
      (Nat.le_refl _) (Nat.le_refl _) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have unchanged : a.val.mem = s.mem := ValueDot64.prepare_mem M 1024 512 s
  have w : ForwardProbabilities.Weights .first a.val := fun i live =>
    (congrFun (congrFun unchanged _) i).trans (weights i live)
  have k : MemoryAs a.val "candidate_vto_copy_19" 131072 (fun _ => bf keyLatent) := fun i live =>
    (congrFun (congrFun unchanged _) i).trans (latent i live)
  have words : Result t.val .first := first_at rest 1024 a.val axes w k
  exact ⟨t.val, pin (pin (pre.concat run) (ValueDot64.split 1024 512).symm) ValueDot64.code_exact, words⟩

private theorem second_word (rest : Algebra Word) (m n : Nat) (s : State Word)
    (axes : ValueDot79.Axes m n s) (fits : n ≤ 512)
    (weights : ForwardProbabilities.Weights .second s)
    (latent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf keyLatent))
    (i : XY m n) :
    (ValueDot79.work (machine rest) m n s axes).val.mem "candidate_vmm_6" (addr i) =
      bf (rowWord (causal i.1.val)) := by
  simp only [ValueDot79.work]
  erw [State.scatter_readback "candidate_vmm_6" addr _ _ i (injective_addr m n fits)]
  let left : Values Word .bf16 [m,128] := fun j =>
    let off := j.1.val * 128 + j.2.1.val
    (s.mem "candidate_vto_copy_29" (off / 16384 % 8 * 16384 + off / 128 % 128 * 128 + j.2.1.val % 128)).read .bf16
  let right : Values Word .bf16 [128,n] := fun j =>
    let off := j.1.val * 512 + j.2.1.val
    (s.mem "candidate_vto_copy_19" (off / 512 % 128 * 512 + j.2.1.val % 512 + 65536)).read .bf16
  exact ForwardValueWords.dot (machine rest) (causal i.1.val) left right i
    (fun lane => mask_weight s .second i.1.val lane weights)
    (fun lane => latent_word s i.2.1.val lane.val 65536 (by decide) latent)

attribute [local irreducible] ValueDot79.work in
private theorem second_at (rest : Algebra Word) (m : Nat) (s : State Word)
    (axes : ValueDot79.Axes m 512 s) (weights : ForwardProbabilities.Weights .second s)
    (latent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf keyLatent)) :
    MemoryAs (ValueDot79.work (machine rest) m 512 s axes).val "candidate_vmm_6" (m * 512)
      (fun off => bf (rowWord (causal (off / 512)))) := by
  intro index live
  let i := FP.DenseTile.matrixIndex m 512 index live
  have location : addr i = index := by
    simpa only [addr, i, TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero, Nat.zero_add]
      using FP.DenseTile.matrixIndex_offset m 512 index live
  have word := second_word rest m 512 s axes (Nat.le_refl _) weights latent i
  exact (congrArg ((ValueDot79.work (machine rest) m 512 s axes).val.mem "candidate_vmm_6") location.symm).trans word

attribute [local irreducible] ValueDot79.prepare ValueDot79.work in
theorem second (rest : Algebra Word) (s : State Word)
    (weights : ForwardProbabilities.Weights .second s)
    (latent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf keyLatent)) :
    ∃ t, Trace (backend rest) bounds ((body.drop (offset .second)).take 8) s t ∧ Result t .second := by
  let M := machine rest
  let a := ValueDot79.prepare M 1024 512 s
  let axes := ValueDot79.prepared M 1024 512 s
  let t := ValueDot79.work M 1024 512 a.val axes
  have pre : Trace (model M) bounds (ValueDot79.start 1024 512) s a.val :=
    ⟨a.property, ValueDot79.safePrepare M 1024 512 s bounds⟩
  have run : Trace (model M) bounds (ValueDot79.body 1024 512) a.val t.val :=
    ⟨t.property, ValueDot79.safeWork M 1024 512 a.val axes bounds
      (Nat.le_refl _) (Nat.le_refl _) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have unchanged : a.val.mem = s.mem := ValueDot79.prepare_mem M 1024 512 s
  have w : ForwardProbabilities.Weights .second a.val := fun i live =>
    (congrFun (congrFun unchanged _) i).trans (weights i live)
  have k : MemoryAs a.val "candidate_vto_copy_19" 131072 (fun _ => bf keyLatent) := fun i live =>
    (congrFun (congrFun unchanged _) i).trans (latent i live)
  have words : Result t.val .second := second_at rest 1024 a.val axes w k
  exact ⟨t.val, pin (pin (pre.concat run) (ValueDot79.split 1024 512).symm) ValueDot79.code_exact, words⟩

#axiomsClean first
#axiomsClean second
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.ForwardValueDots
