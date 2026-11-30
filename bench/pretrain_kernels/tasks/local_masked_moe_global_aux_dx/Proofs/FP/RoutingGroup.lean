import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.SortSample
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.ZeroStage
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.SelectionReadback
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.RoutingMask
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.ExpertCount

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Routing

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Window Outside)
open VeriTile.Triton.FP.MaskedSeqAuxBackward.Sort (Regions SortBounds)
open CounterexampleInputs (model)
open CounterexampleWords (active selected count)

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

structure Group where
  regions : Regions
  scatter : Scatter.Names
  gate : RegionName
  present : RegionName
  enabled : RegionName
  mask : RegionName
  valueStem : String
  indexStem : String
  zeroStem : String
  presentStem : String
  enabledStem : String
  maskStem : String

def groupCode (d : Group) : List ComputeStmt :=
  (SortExecution.valueCode d.valueStem d.regions ++ SortExecution.indexCode d.indexStem d.regions) ++
  ZeroStage.code d.zeroStem d.scatter.zeros ++
  Scatter.code d.scatter ++
  DenseBool.code 512 d.presentStem (presentExpr d.presentStem d.scatter.destination) d.present ++
  DenseBool.code 32 d.enabledStem (activeExpr d.enabledStem d.gate) d.enabled ++
  DenseBool.code 512 d.maskStem (maskExpr d.maskStem d.present d.enabled) d.mask

def groupWrites (d : Group) : List Window :=
  [(d.regions.value, 512), (d.regions.index, 512), (d.scatter.zeros, 512),
    (d.scatter.destination, 512), (d.present, 512), (d.enabled, 32), (d.mask, 512)]

structure GroupBounds (d : Group) (b : RegionName → Nat) : Prop where
  sort : SortBounds d.regions b
  zeros : 512 ≤ b d.scatter.zeros
  index : 512 ≤ b d.scatter.sortedIndices
  scatter : 512 ≤ b d.scatter.destination
  gate : 32 ≤ b d.gate
  present : 512 ≤ b d.present
  enabled : 32 ≤ b d.enabled
  mask : 512 ≤ b d.mask

structure GroupLinks (d : Group) : Prop where
  cleanValue : d.regions.clean ≠ d.regions.value
  index : d.scatter.sortedIndices = d.regions.index
  indexZeros : d.scatter.sortedIndices ≠ d.scatter.zeros
  gateValue : d.gate ≠ d.regions.value
  gateIndex : d.gate ≠ d.regions.index
  gateZeros : d.gate ≠ d.scatter.zeros
  gateScatter : d.gate ≠ d.scatter.destination
  gatePresent : d.gate ≠ d.present
  presentEnabled : d.present ≠ d.enabled
  enabledMask : d.enabled ≠ d.mask

private theorem excludes (r : RegionName) (off : Nat) (writes : List Window)
    (never : r ∉ writes.map Prod.fst) : Outside writes r off := by
  intro w included
  left
  intro equal
  apply never
  rw [equal]
  exact List.mem_map.mpr ⟨w, included, rfl⟩

theorem select_group (rest : Algebra Word) (d : Group) (group : Bool)
    (b : RegionName → Nat) (fits : GroupBounds d b) (links : GroupLinks d) (s : State Word)
    (values : ∀ i : Fin 512, (s.mem d.regions.clean i.val).read .real = SortWitness.scores i)
    (gate : ∀ i : Fin 32, s.mem d.gate i.val = Cell.mk .bool (!(active group i.val))) :
    ∃ t, Trace (model rest) b (groupCode d) s t ∧ Frames (groupWrites d) s t ∧
      (∀ i : Fin 512, t.mem d.mask i.val =
        Cell.mk .bool (active group (i.val / 16) && selected (i.val / 16) (i.val % 16))) ∧
      (∀ i : Fin 32, t.mem d.enabled i.val = Cell.mk .bool (active group i.val)) := by
  obtain ⟨sorted, sortedTrace, sortedFrame, sortedCells⟩ :=
    SortExecution.sort_sample d.valueStem d.indexStem rest d.regions b fits.sort s links.cleanValue values
  obtain ⟨zeroed, zerosTrace, zerosFrame, zeros⟩ :=
    ZeroStage.execute d.zeroStem d.scatter.zeros (model rest) sorted b fits.zeros
  obtain ⟨scattered, scatterRan, scatterSafe, chosen, scatterKeep⟩ :=
    SelectionReadback.selected_readback d.scatter (model rest) b fits.zeros fits.index fits.scatter
      zeroed zeros (fun i => by
        rw [zerosFrame _ _ (excludes _ _ _ (by simpa using links.indexZeros)), links.index]
        exact sortedCells i)
  have scatterFrame : Frames [(d.scatter.destination, 512)] zeroed scattered := by
    intro region off outside
    exact scatterKeep region off (outside (d.scatter.destination, 512) (by simp))
  obtain ⟨present, presentTrace, presentFrame, presentCells⟩ :=
    present_rows d.presentStem d.scatter.destination d.present (model rest) b scattered
      fits.scatter fits.present chosen
  have prefixFrame := sortedFrame.append (zerosFrame.append (scatterFrame.append presentFrame))
  have gateCells (i : Fin 32) :
      present.mem d.gate i.val = Cell.mk .bool (!(active group i.val)) := by
    rw [prefixFrame _ _ (excludes _ _ _ (by
      simp [links.gateValue, links.gateIndex, links.gateZeros, links.gateScatter, links.gatePresent]))]
    exact gate i
  obtain ⟨enabled, enabledTrace, enabledFrame, enabledCells⟩ :=
    active_rows d.enabledStem group d.gate d.enabled (model rest) b present
      fits.gate fits.enabled gateCells
  obtain ⟨t, maskTrace, maskFrame, maskCells⟩ :=
    routing_mask d.maskStem group d.present d.enabled d.mask (model rest) b enabled
      fits.present fits.enabled fits.mask (fun i => by
        rw [enabledFrame _ _ (excludes _ _ _ (by simpa using links.presentEnabled))]
        exact presentCells i) enabledCells
  have scatterTrace : Trace (model rest) b (Scatter.code d.scatter) zeroed scattered :=
    ⟨scatterRan, scatterSafe⟩
  refine ⟨t, sortedTrace.concat (zerosTrace.concat (scatterTrace.concat
    (presentTrace.concat (enabledTrace.concat maskTrace)))),
    sortedFrame.append (zerosFrame.append (scatterFrame.append
      (presentFrame.append (enabledFrame.append maskFrame)))), maskCells, ?_⟩
  intro i
  rw [maskFrame _ _ (excludes _ _ _ (by simpa using links.enabledMask))]
  exact enabledCells i

theorem count_experts (rest : Algebra Word) (names : ExpertCount.Names) (group : Bool)
    (b : RegionName → Nat) (s : State Word) (input : 512 ≤ b names.source)
    (output : 16 ≤ b names.destination)
    (mask : ∀ i : Fin 512, s.mem names.source i.val =
      Cell.mk .bool (active group (i.val / 16) && selected (i.val / 16) (i.val % 16))) :
    ∃ t, Trace (model rest) b (ExpertCount.code names) s t ∧ Frames [(names.destination, 16)] s t ∧
      ∀ expert : Fin 16, t.mem names.destination expert.val = Cell.mk .int (count group expert.val) := by
  obtain ⟨t, ran, safe, result, keep⟩ :=
    ExpertCount.execute names (model rest) b input output s
  refine ⟨t, ⟨ran, safe⟩, ?_, ?_⟩
  · intro r off outside
    exact keep r off (outside (names.destination, 16) (by simp))
  · intro expert
    rw [result, ExpertCount.total_for_mask names s (fun row e => active group row && selected row e)
      expert.val expert.isLt (fun row within => ?_) 32 (by decide)]
    · rfl
    · have fit := expert.isLt
      have off_eq : ExpertCount.address expert.val row = row * 16 + expert.val := by
        simp only [ExpertCount.address, Nat.add_comm]
      let i : Fin 512 := ⟨row * 16 + expert.val, by omega⟩
      rw [off_eq, mask i]
      have quot : i.val / 16 = row := by dsimp [i]; omega
      have rem : i.val % 16 = expert.val := by dsimp [i]; omega
      rw [quot, rem]

#axiomsClean select_group
#axiomsClean count_experts

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Routing
