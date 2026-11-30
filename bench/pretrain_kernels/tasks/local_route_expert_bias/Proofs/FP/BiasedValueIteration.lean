import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedValueCut

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

def biasedValueRanging (d : Scratch) : List ComputeStmt :=
  biasedValueRankStart d ++ [.forRangeDyn biasedValueRanks.other (.constNat 0) (.constNat 128) (.constNat 1) (biasedValueRankLoop d)]

def biasedValueSelecting (d : Scratch) : List ComputeStmt :=
  biasedValueRanging d ++ (biasedValueCutStart d ++
    [.forRangeDyn biasedValueCuts.cutoff (.constNat 0) (.constNat 128) (.constNat 1) (biasedValueCutLoop d)])

theorem biasedValue_code (d : Scratch) : (biasedSortedValue d).surfaceBody=biasedValueSelecting d++biasedValueCutTail d := by
  rw [biasedValueRank_split,biasedValueCut_split]
  simp only [biasedValueSelecting,biasedValueRanging,List.append_assoc]

theorem biasedValue_ranks {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 32768≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=vals i) :
    ∃ t, Trace (model rest eq lt) b (biasedValueRanging d) s t ∧
      RankReady biasedValueRanks d t vals (computeRank eq lt vals 128) ∧ t.mem=s.mem := by
  let M := model rest eq lt
  let setup := biasedValueRankSetup M d s
  have ready : RankReady biasedValueRanks d setup.val vals (computeRank eq lt vals 0) :=
    biasedValueRank_setup_ready M d s vals read (load_identity rest eq lt)
  have next (cur : Nat) (z : State α) (_ : cur<128)
      (ok : RankReady biasedValueRanks d z vals (computeRank eq lt vals cur)) :
      ∃ t, run M (biasedValueRankLoop d) (z.setReg biasedValueRanks.other .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (biasedValueRankLoop d) (z.setReg biasedValueRanks.other .nat [] (fun _=>cur)) ∧
        RankReady biasedValueRanks d t vals (computeRank eq lt vals (cur+1)) ∧ t.mem=z.mem := by
    let out := biasedValueRankStep rest eq lt d z vals (computeRank eq lt vals cur) cur ok
    refine ⟨out.val,out.property,biasedValueRank_step_safe rest eq lt d z vals _ cur ok b bound,?_,rfl⟩
    rw [rank_succ]
    exact biasedValueRank_step_ready rest eq lt d z vals _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := loop_verified rest eq lt b d biasedValueRanks (biasedValueRankLoop d)
    vals 128 next 0 (by decide) setup.val ready
  exact ⟨t,Trace.concat ⟨setup.property,biasedValueRank_setup_safe M d s b bound⟩
    (Trace.rangeStmt ran safe),reg,mem⟩

theorem biasedValue_selects {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 32768≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=vals i) :
    let chosen := selectedRanks (computeRank eq lt vals 128)
    ∃ t, Trace (model rest eq lt) b (biasedValueSelecting d) s t ∧
      CutReady biasedValueRanks biasedValueCuts t chosen (computeCut chosen 128) ∧ t.mem=s.mem := by
  let M := model rest eq lt
  let ranks := computeRank eq lt vals 128
  let chosen := selectedRanks ranks
  obtain ⟨ranked,rankTrace,rankReady,rankMem⟩ := biasedValue_ranks rest eq lt d s b bound vals read
  let setup := biasedValueCutSetup M d ranked vals ranks rankReady
  have ready : CutReady biasedValueRanks biasedValueCuts setup.val chosen (computeCut chosen 0) :=
    biasedValueCut_setup_ready M d ranked vals ranks rankReady
  have next (cur : Nat) (z : State α) (_ : cur<128)
      (ok : CutReady biasedValueRanks biasedValueCuts z chosen (computeCut chosen cur)) :
      ∃ t, run M (biasedValueCutLoop d) (z.setReg biasedValueCuts.cutoff .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (biasedValueCutLoop d) (z.setReg biasedValueCuts.cutoff .nat [] (fun _=>cur)) ∧
        CutReady biasedValueRanks biasedValueCuts t chosen (computeCut chosen (cur+1)) ∧ t.mem=z.mem := by
    let out := biasedValueCutStep M d z chosen (computeCut chosen cur) cur ok
    refine ⟨out.val,out.property,biasedValueCut_step_safe M d z chosen _ cur ok b,?_,rfl⟩
    rw [cut_succ]
    exact biasedValueCut_step_ready M d z chosen _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := cut_loop M b biasedValueRanks biasedValueCuts (biasedValueCutLoop d)
    chosen 128 next 0 (by decide) setup.val ready
  refine ⟨t,Trace.concat rankTrace
    (Trace.concat ⟨setup.property,biasedValueCut_setup_safe M d ranked vals ranks rankReady b⟩
      (Trace.rangeStmt ran safe)),reg,?_⟩
  exact mem.trans ((biasedValueCut_setup_memory M d ranked vals ranks rankReady).trans rankMem)

#axiomsClean biasedValue_code
#axiomsClean biasedValue_selects
end
end VeriTile.Triton.FP.RouterScratch
