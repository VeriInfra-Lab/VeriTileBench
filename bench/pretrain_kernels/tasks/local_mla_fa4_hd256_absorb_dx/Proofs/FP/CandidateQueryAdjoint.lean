import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateQueryTileWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateBackwardSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateGradientNarrow

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateQueryAdjoint

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp read_fp headLane32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot (zero_mul_head)
open CandidateBackwardSource (targetBody donorBody slice limits former)

noncomputable section
set_option maxRecDepth 23500
set_option maxHeartbeats 5700000
attribute [local irreducible] Transfers

def offset : Sequence → Nat
  | .first => 512
  | .second => 635

def deltaPort : Sequence → RegionName
  | .first => "candidate_vmul_25"
  | .second => "candidate_vmul_30"

def keyPort : Sequence → RegionName
  | .first => "candidate_vto_copy_37"
  | .second => "candidate_vto_copy_45"

private def dotPort : Sequence → RegionName
  | .first => "candidate_vbmm_12"
  | .second => "candidate_vbmm_17"

def resultPort : Sequence → RegionName
  | .first => "candidate_vto_copy_41"
  | .second => "candidate_vto_copy_49"

private def dotRegisters : List (RegName × RegName) :=
  [("r98_row", "r124_row"),
   ("r98_col", "r124_col"),
   ("r98_lane", "r124_lane"),
   ("r98_group", "r124_group"),
   ("r98_left", "r124_left"),
   ("r98_right", "r124_right"),
   ("r98_value", "r124_value")]

private def dotRegions : List (RegionName × RegionName) :=
  [("candidate_vmul_25", "candidate_vmul_30"),
   ("candidate_vto_copy_37", "candidate_vto_copy_45"),
   ("candidate_vbmm_12", "candidate_vbmm_17")]

private def dotNames : Sequence → Renaming
  | .first => ⟨Equiv.refl _, Equiv.refl _⟩
  | .second => ⟨dotRegisters.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
      dotRegions.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private theorem dot_source (seq : Sequence) :
    ProgramCorrespondence (dotNames seq) (CandidateQueryTile.code 128 256).surfaceBody
      (slice targetBody (offset seq) 4) := by
  rw [CandidateQueryTile.source]
  cases seq <;> prove_reduction_correspondence

private theorem products (seq : Sequence) (s : State Word)
    (delta : MemoryAs s (deltaPort seq) 131072 (fun _ => fp zero32))
    (key : MemoryAs s (keyPort seq) 262144 (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0))))) :
    CandidateQueryTileWords.Products (relabel (dotNames seq).symm s) := by
  have left := source_memory (names := dotNames seq) (source := "candidate_vmul_25")
    (show (dotNames seq).regions "candidate_vmul_25" = deltaPort seq by cases seq <;> decide +kernel) delta
  have right := source_memory (names := dotNames seq) (source := "candidate_vto_copy_37")
    (show (dotNames seq).regions "candidate_vto_copy_37" = keyPort seq by cases seq <;> decide +kernel) key
  intro i j a b
  rw [left i a, right j b]
  simp only [read_fp]
  exact zero_mul_head Bool.false _

attribute [local irreducible] relabel local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
private theorem dot (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (delta : MemoryAs s (deltaPort seq) 131072 (fun _ => fp zero32))
    (key : MemoryAs s (keyPort seq) 262144 (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0))))) :
    ∃ t, Trace (backend rest) limits (slice targetBody (offset seq) 4) s t ∧
      MemoryAs t (dotPort seq) 262144 (fun _ => fp zero32) := by
  obtain ⟨t, ran, zeros⟩ := CandidateQueryTileWords.execute rest (sourceBounds (dotNames seq) limits)
    (relabel (dotNames seq).symm s) (products seq s delta key)
    (by cases seq <;> decide +kernel) (by cases seq <;> decide +kernel) (by cases seq <;> decide +kernel)
  exact ⟨relabel (dotNames seq) t, (dot_source seq).transfer_trace (backend rest) limits s t ran.ran ran.safe,
    target_memory (names := dotNames seq) (target := dotPort seq) (by cases seq <;> decide +kernel) zeros⟩

open local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientNarrow (input output)

private def castRegisters : Sequence → List (RegName × RegName)
  | .first => [("r105_z", "r99_z"), ("r105_value", "r99_value"),
      ("r106_z", "r100_z"), ("r106_value", "r100_value")]
  | .second => [("r128_z", "r125_z"), ("r128_value", "r125_value"),
      ("r129_z", "r126_z"), ("r129_value", "r126_value")]

private def castRegions : Sequence → List (RegionName × RegionName)
  | .first => [("candidate_vbmm_13", "candidate_vbmm_12"),
      ("candidate_vmul_28", "candidate_vmul_26"), ("candidate_vto_copy_49", "candidate_vto_copy_41")]
  | .second => [("candidate_vbmm_18", "candidate_vbmm_17"),
      ("candidate_vmul_34", "candidate_vmul_31"), ("candidate_vto_copy_58", "candidate_vto_copy_49")]

private def castNames (seq : Sequence) : Renaming :=
  ⟨(castRegisters seq).foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    (castRegions seq).foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def oldCastOffset (seq : Sequence) :=
  local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientNarrow.offset seq .scale

private theorem cast_source (seq : Sequence) :
    ProgramCorrespondence (castNames seq) (slice donorBody (oldCastOffset seq) 10)
      (slice targetBody (offset seq + 4) 10) := by
  cases seq <;> prove_reduction_correspondence

private def firstPorts : List RegionName := ["candidate_vbmm_13", "candidate_vmul_28", "candidate_vto_copy_49"]
private def secondPorts : List RegionName := ["candidate_vbmm_18", "candidate_vmul_34", "candidate_vto_copy_58"]

private theorem first_capacity (r : RegionName) (seen : r ∈ firstPorts) :
    former r = sourceBounds (castNames .first) limits r :=
  of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
    firstPorts.all (fun p => decide (former p = sourceBounds (castNames .first) limits p)) = Bool.true) r seen)

private theorem second_capacity (r : RegionName) (seen : r ∈ secondPorts) :
    former r = sourceBounds (castNames .second) limits r :=
  of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
    secondPorts.all (fun p => decide (former p = sourceBounds (castNames .second) limits p)) = Bool.true) r seen)

private theorem cast_bounds (M : Algebra Word) (seq : Sequence) :
    Transfers M former (sourceBounds (castNames seq) limits) (slice donorBody (oldCastOffset seq) 10) := by
  cases seq
  · prove_bound_transfer first_capacity
  · prove_bound_transfer second_capacity

private theorem cast_layout (seq : Sequence) :
    slice donorBody (oldCastOffset seq) 5 ++ slice donorBody (oldCastOffset seq + 5) 5 =
      slice donorBody (oldCastOffset seq) 10 := by cases seq <;> rfl

attribute [local irreducible] relabel local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
private theorem cast (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (zero : MemoryAs s (dotPort seq) 262144 (fun _ => fp zero32)) :
    ∃ t, Trace (backend rest) limits (slice targetBody (offset seq + 4) 10) s t ∧
      MemoryAs t (resultPort seq) 262144 (fun _ => bf plus16) := by
  let seed := relabel (castNames seq).symm s
  obtain ⟨a, scale, scaled⟩ := local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientNarrow.execute rest seq .scale seed
    (source_memory (names := castNames seq) (source := input seq .scale)
      (by cases seq <;> decide +kernel) zero)
  have known : MemoryAs a (input seq .key) 262144 (fun _ => fp zero32) := by cases seq <;> exact scaled
  obtain ⟨t, narrowed, result⟩ := local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientNarrow.execute rest seq .key a known
  have narrow : Trace (backend rest) former (slice donorBody (oldCastOffset seq + 5) 5) a t := by cases seq <;> exact narrowed
  have ran : Trace (backend rest) former (slice donorBody (oldCastOffset seq) 10) seed t :=
    pin (scale.concat narrow) (cast_layout seq)
  have safe := trace (backend rest) former (sourceBounds (castNames seq) limits)
    _ (cast_bounds (backend rest) seq) _ ran.safe
  exact ⟨relabel (castNames seq) t, (cast_source seq).transfer_trace (backend rest) limits s t ran.ran safe,
    target_memory (names := castNames seq) (source := output seq .key) (target := resultPort seq)
      (by cases seq <;> decide +kernel) result⟩

private theorem layout (seq : Sequence) :
    slice targetBody (offset seq) 4 ++ slice targetBody (offset seq + 4) 10 =
      slice targetBody (offset seq) 14 := by cases seq <;> rfl

attribute [local irreducible] local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (delta : MemoryAs s (deltaPort seq) 131072 (fun _ => fp zero32))
    (key : MemoryAs s (keyPort seq) 262144 (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0))))) :
    ∃ t, Trace (backend rest) limits (slice targetBody (offset seq) 14) s t ∧
      MemoryAs t (resultPort seq) 262144 (fun _ => bf plus16) := by
  obtain ⟨a, product, zero⟩ := dot rest seq s delta key
  obtain ⟨t, narrow, result⟩ := cast rest seq a zero
  exact ⟨t, pin (product.concat narrow) (layout seq), result⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateQueryAdjoint
