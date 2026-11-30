import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedIndexCut

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

def biasedIndexRanging (d : Scratch) : List ComputeStmt :=
  biasedIndexRankStart d ++ [.forRangeDyn biasedIndexRanks.other (.constNat 0) (.constNat 128) (.constNat 1) (biasedIndexRankLoop d)]

def biasedIndexSelecting (d : Scratch) : List ComputeStmt :=
  biasedIndexRanging d ++ (biasedIndexCutStart d ++
    [.forRangeDyn biasedIndexCuts.cutoff (.constNat 0) (.constNat 128) (.constNat 1) (biasedIndexCutLoop d)])

theorem biasedIndex_code (d : Scratch) : (biasedSortedIndex d).surfaceBody=biasedIndexSelecting d++biasedIndexCutTail d := by
  rw [biasedIndexRank_split,biasedIndexCut_split]
  simp only [biasedIndexSelecting,biasedIndexRanging,List.append_assoc]

theorem biasedIndex_ranks {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 32768≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=vals i) :
    ∃ t, Trace (model rest eq lt) b (biasedIndexRanging d) s t ∧
      RankReady biasedIndexRanks d t vals (computeRank eq lt vals 128) ∧ t.mem=s.mem := by
  let M := model rest eq lt
  let setup := biasedIndexRankSetup M d s
  have ready : RankReady biasedIndexRanks d setup.val vals (computeRank eq lt vals 0) :=
    biasedIndexRank_setup_ready M d s vals read (load_identity rest eq lt)
  have next (cur : Nat) (z : State α) (_ : cur<128)
      (ok : RankReady biasedIndexRanks d z vals (computeRank eq lt vals cur)) :
      ∃ t, run M (biasedIndexRankLoop d) (z.setReg biasedIndexRanks.other .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (biasedIndexRankLoop d) (z.setReg biasedIndexRanks.other .nat [] (fun _=>cur)) ∧
        RankReady biasedIndexRanks d t vals (computeRank eq lt vals (cur+1)) ∧ t.mem=z.mem := by
    let out := biasedIndexRankStep rest eq lt d z vals (computeRank eq lt vals cur) cur ok
    refine ⟨out.val,out.property,biasedIndexRank_step_safe rest eq lt d z vals _ cur ok b bound,?_,rfl⟩
    rw [rank_succ]
    exact biasedIndexRank_step_ready rest eq lt d z vals _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := loop_verified rest eq lt b d biasedIndexRanks (biasedIndexRankLoop d)
    vals 128 next 0 (by decide) setup.val ready
  exact ⟨t,Trace.concat ⟨setup.property,biasedIndexRank_setup_safe M d s b bound⟩
    (Trace.rangeStmt ran safe),reg,mem⟩

theorem biasedIndex_selects {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 32768≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=vals i) :
    let chosen := selectedRanks (computeRank eq lt vals 128)
    ∃ t, Trace (model rest eq lt) b (biasedIndexSelecting d) s t ∧
      CutReady biasedIndexRanks biasedIndexCuts t chosen (computeCut chosen 128) ∧ t.mem=s.mem := by
  let M := model rest eq lt
  let ranks := computeRank eq lt vals 128
  let chosen := selectedRanks ranks
  obtain ⟨ranked,rankTrace,rankReady,rankMem⟩ := biasedIndex_ranks rest eq lt d s b bound vals read
  let setup := biasedIndexCutSetup M d ranked vals ranks rankReady
  have ready : CutReady biasedIndexRanks biasedIndexCuts setup.val chosen (computeCut chosen 0) :=
    biasedIndexCut_setup_ready M d ranked vals ranks rankReady
  have next (cur : Nat) (z : State α) (_ : cur<128)
      (ok : CutReady biasedIndexRanks biasedIndexCuts z chosen (computeCut chosen cur)) :
      ∃ t, run M (biasedIndexCutLoop d) (z.setReg biasedIndexCuts.cutoff .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (biasedIndexCutLoop d) (z.setReg biasedIndexCuts.cutoff .nat [] (fun _=>cur)) ∧
        CutReady biasedIndexRanks biasedIndexCuts t chosen (computeCut chosen (cur+1)) ∧ t.mem=z.mem := by
    let out := biasedIndexCutStep M d z chosen (computeCut chosen cur) cur ok
    refine ⟨out.val,out.property,biasedIndexCut_step_safe M d z chosen _ cur ok b,?_,rfl⟩
    rw [cut_succ]
    exact biasedIndexCut_step_ready M d z chosen _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := cut_loop M b biasedIndexRanks biasedIndexCuts (biasedIndexCutLoop d)
    chosen 128 next 0 (by decide) setup.val ready
  refine ⟨t,Trace.concat rankTrace
    (Trace.concat ⟨setup.property,biasedIndexCut_setup_safe M d ranked vals ranks rankReady b⟩
      (Trace.rangeStmt ran safe)),reg,?_⟩
  exact mem.trans ((biasedIndexCut_setup_memory M d ranked vals ranks rankReady).trans rankMem)

#axiomsClean biasedIndex_code
#axiomsClean biasedIndex_selects
end
end VeriTile.Triton.FP.RouterScratch
