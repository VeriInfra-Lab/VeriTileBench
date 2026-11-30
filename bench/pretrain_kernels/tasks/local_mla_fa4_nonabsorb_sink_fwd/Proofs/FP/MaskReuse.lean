import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original16ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original17ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RegisterRenaming

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.MaskReuse

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.Structural.RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore
  (model MemoryAs predicate causalOff runOriginal16 safeOriginal16 stageWordsOriginal16 frameOriginal16
   bf oldCausalWord runOriginal17 safeOriginal17 stageWordsOriginal17 frameOriginal17)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option pp.maxSteps 260

private def names : Renaming :=
  Renaming.registerOnly
    ((Equiv.swap "r16_z" "r18_z").trans (Equiv.swap "r16_value" "r18_value"))


private theorem z_name : names.registers "r16_z" = "r18_z" := by decide +kernel
private theorem value_name : names.registers "r16_value" = "r18_value" := by decide +kernel

private def renamed (rows : Nat) : ComputeKernel :=
  let vtriu_ptr : RegionName := "vtriu"
  triton {
    r18_z = tl.arange($(rows))
    r18_value = tl.where((r18_z % $(128)) >= ((r18_z / $(128)) % $(128)) + $(1), true, false)
    r18_value = tl.broadcast_to(r18_value, [$(rows)])
    tl.store($(vtriu_ptr) + r18_z, r18_value)
  }

theorem correspondence (rows : Nat) :
    ProgramCorrespondence names (_root_.VeriTile.Triton.FP.NonAbsorbWideScore.widthOriginal16 rows).surfaceBody (renamed rows).surfaceBody := by
  let z := reference names .nat [rows] "r16_z"
  let value := reference names .bool [rows] "r16_value"
  let tile := RegisterRenaming.range names rows
  let div := division names .nat Broadcast.scalarR z (natural_constant names 128)
  let rem := remainder names .nat Broadcast.scalarR div (natural_constant names 128)
  let right := addition names .nat Broadcast.scalarR rem (natural_constant names 1)
  let left := remainder names .nat Broadcast.scalarR z (natural_constant names 128)
  let test := greater_or_equal names .nat Broadcast.nil.consSame left right
  let yes := scalar_broadcast names [rows] (boolean_constant names Bool.true)
  let no := scalar_broadcast names [rows] (boolean_constant names Bool.false)
  let choose := select names test yes no
  have whole := ProgramCorrespondence.cons (expression_assignment names .nat [rows] "r16_z" tile)
    (ProgramCorrespondence.cons (expression_assignment names .bool [rows] "r16_value" choose)
      (ProgramCorrespondence.cons (expression_assignment names .bool [rows] "r16_value" value)
        (ProgramCorrespondence.cons (expression_store names .bool [rows] ⟨"vtriu"⟩ z value)
          ProgramCorrespondence.empty)))
  rw [z_name,value_name] at whole
  exact whole

theorem source : (renamed 16384).surfaceBody = (Kernels.original.surfaceBody.drop 90).take 4 := rfl

attribute [local irreducible] runOriginal16 in
theorem execute (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (capacity : 16384 ≤ limits "vtriu") :
    ∃ t, Trace (model rest) limits ((Kernels.original.surfaceBody.drop 90).take 4) s t ∧
      MemoryAs t "vtriu" 16384 (fun i => predicate (causalOff i)) ∧
      ∀ (r : RegionName) (i : Nat), r ≠ "vtriu" ∨ 16384 ≤ i → t.mem r i = s.mem r i := by
  let seed := relabel names.symm s
  let result := runOriginal16 rest 16384 seed
  have checked := safeOriginal16 rest 16384 seed limits (Nat.le_refl _) capacity
  obtain ⟨ran, safe⟩ := (correspondence 16384).transfer (model rest) limits s result.val
    result.property checked
  refine ⟨relabel names result.val, ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa only [source] using ran
  · simpa only [source] using safe
  · exact stageWordsOriginal16 rest 16384 seed (Nat.le_refl _)
  · exact frameOriginal16 rest 16384 seed

#axiomsClean execute
#axiomsClean correspondence
#axiomsClean source

private def valueNames : Renaming :=
  Renaming.registerOnly
    ((Equiv.swap "r17_z" "r19_z").trans (Equiv.swap "r17_value" "r19_value"))


private theorem value_z_name : valueNames.registers "r17_z" = "r19_z" := by decide +kernel
private theorem value_slot_name : valueNames.registers "r17_value" = "r19_value" := by decide +kernel

private def renamedValue (rows : Nat) : ComputeKernel :=
  let vtriu_ptr : RegionName := "vtriu"
  let vmasked_fill_ptr : RegionName := "vmasked_fill"
  triton {
    r19_z = tl.arange($(rows))
    r19_value = tl.where(tl.load($(vtriu_ptr) + ((((r19_z / $(128)) % $(128)) * $(128)) + (r19_z % $(128))), dtype=tl.int1), tl.cast(-338953138925153547590470800371487866880.0, tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r19_value = r19_value.to(tl.bfloat16)
    r19_value = tl.broadcast_to(r19_value, [$(rows)])
    tl.store($(vmasked_fill_ptr) + r19_z, r19_value)
  }

theorem value_correspondence (rows : Nat) :
    ProgramCorrespondence valueNames
      (_root_.VeriTile.Triton.FP.NonAbsorbWideScore.widthOriginal17 rows).surfaceBody
      (renamedValue rows).surfaceBody := by
  let z := reference valueNames .nat [rows] "r17_z"
  let word := reference valueNames .bf16 [rows] "r17_value"
  let tile := RegisterRenaming.range valueNames rows
  let chunk := natural_constant valueNames 128
  let div := division valueNames .nat Broadcast.scalarR z chunk
  let rem := remainder valueNames .nat Broadcast.scalarR div chunk
  let row := multiplication valueNames .nat Broadcast.scalarR rem chunk
  let col := remainder valueNames .nat Broadcast.scalarR z chunk
  let offset := addition valueNames .nat Broadcast.nil.consSame row col
  let test := region_load valueNames .bool ⟨"vtriu"⟩ offset .zero
  let minWord := real_constant valueNames (-338953138925153547590470800371487866880.0)
  let yes := scalar_broadcast valueNames [rows] (cast valueNames .real .bf16 minWord)
  let no := scalar_broadcast valueNames [rows] (cast valueNames .real .bf16 (real_constant valueNames 0.0))
  let choose := select valueNames test yes no
  let converted := cast valueNames .bf16 .bf16 (precision_scope valueNames .bf16 .fp32 word)
  have whole := ProgramCorrespondence.cons (expression_assignment valueNames .nat [rows] "r17_z" tile)
    (ProgramCorrespondence.cons (expression_assignment valueNames .bf16 [rows] "r17_value" choose)
      (ProgramCorrespondence.cons (expression_assignment valueNames .bf16 [rows] "r17_value" converted)
        (ProgramCorrespondence.cons (expression_assignment valueNames .bf16 [rows] "r17_value" word)
          (ProgramCorrespondence.cons (expression_store valueNames .bf16 [rows] ⟨"vmasked_fill"⟩ z word)
            ProgramCorrespondence.empty))))
  rw [value_z_name,value_slot_name] at whole
  exact whole

theorem value_source :
    (renamedValue 32768).surfaceBody = (Kernels.original.surfaceBody.drop 94).take 5 := rfl

attribute [local irreducible] runOriginal17 in
theorem execute_value (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (loadCapacity : 16384 ≤ limits "vtriu") (storeCapacity : 32768 ≤ limits "vmasked_fill")
    (mask : MemoryAs s "vtriu" 16384 (fun i => predicate (causalOff i))) :
    ∃ t, Trace (model rest) limits ((Kernels.original.surfaceBody.drop 94).take 5) s t ∧
      MemoryAs t "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) ∧
      ∀ (r : RegionName) (i : Nat), r ≠ "vmasked_fill" ∨ 32768 ≤ i → t.mem r i = s.mem r i := by
  let seed := relabel valueNames.symm s
  let result := runOriginal17 rest 32768 seed
  have checked := safeOriginal17 rest 32768 seed limits loadCapacity (Nat.le_refl _) storeCapacity
  obtain ⟨ran, safe⟩ := (value_correspondence 32768).transfer (model rest) limits s result.val
    result.property checked
  refine ⟨relabel valueNames result.val, ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa only [value_source] using ran
  · simpa only [value_source] using safe
  · exact stageWordsOriginal17 rest 32768 seed (Nat.le_refl _) mask
  · exact frameOriginal17 rest 32768 seed

#axiomsClean value_correspondence
#axiomsClean value_source
#axiomsClean execute_value

theorem execute_mask (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (maskCapacity : 16384 ≤ limits "vtriu") (valueCapacity : 32768 ≤ limits "vmasked_fill") :
    ∃ t, Trace (model rest) limits ((Kernels.original.surfaceBody.drop 90).take 9) s t ∧
      MemoryAs t "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) ∧
      ∀ (r : RegionName) (i : Nat), r ≠ "vtriu" → r ≠ "vmasked_fill" → t.mem r i = s.mem r i := by
  obtain ⟨mask, ranMask, maskWords, maskFrame⟩ := execute rest limits s maskCapacity
  obtain ⟨t, ranValue, word, valueFrame⟩ :=
    execute_value rest limits mask maskCapacity valueCapacity maskWords
  have combined : (Kernels.original.surfaceBody.drop 90).take 4 ++
      (Kernels.original.surfaceBody.drop 94).take 5 =
      (Kernels.original.surfaceBody.drop 90).take 9 := by
    simpa only [List.drop_drop] using
      (List.take_add (l := Kernels.original.surfaceBody.drop 90) (i := 4) (j := 5)).symm
  refine ⟨t, combined ▸ ranMask.concat ranValue, word, ?_⟩
  intro r i maskAway valueAway
  exact (valueFrame r i (Or.inl valueAway)).trans (maskFrame r i (Or.inl maskAway))

#axiomsClean execute_mask

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.MaskReuse
