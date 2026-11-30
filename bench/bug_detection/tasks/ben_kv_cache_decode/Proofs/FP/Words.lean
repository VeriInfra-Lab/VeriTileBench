import bench.bug_detection.tasks.ben_kv_cache_decode.Proofs.FP.Input
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.Concrete
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Words
namespace VeriTile.Triton.FP.KVCacheDecode
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.BugDetection.ben_kv_cache_decode.FPWitness
open VeriTile.Triton.FP.TEMlaPair
open VeriTile.Triton.FP.TEMlaPair.Forward (finite_q_zero)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 15000000

theorem qk_visible :
    wordDot 128 (fun i=>queryWord i.val) (fun _=>zero16)=zero32 := by
  simp only [wordDot,widen_zero,finite_q_zero]
  apply fold_fixed
  intro i member
  exact zero_add_zero

theorem qk_future :
    wordDot 128 (fun i=>queryWord i.val) (fun _=>oneBF)=largeSum := by
  unfold wordDot
  rw [show (128 : Nat)=127+1 from rfl,List.finRange_succ_eq_map,List.foldl_cons]
  simp only [List.map_map]
  rw [show (127 : Nat)=126+1 from rfl,List.finRange_succ_eq_map,List.map_cons,List.foldl_cons]
  change ((List.finRange 126).map (fun j=>j.succ.succ)).foldl
      (fun acc k=>FP.add .ieeeValue acc
        (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (queryWord k.val)) (FP.cast .fp32 .ieeeValue oneBF)))
      (FP.add .ieeeValue
        (FP.add .ieeeValue zero32
          (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue largeBF) (FP.cast .fp32 .ieeeValue oneBF)))
        (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue residualBF) (FP.cast .fp32 .ieeeValue oneBF))) =largeSum
  rw [exact_score_before_storage]
  apply fold_fixed
  intro j seen
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp seen
  have nz : k.succ.succ.val≠0 := by simp
  have no : k.succ.succ.val≠1 := by simp
  simp only [queryWord,nz,no,if_false,widen_zero,zero_tail.1,zero_tail.2]

theorem future_key_masked :
    FP.mul .ieeeValue positive32 scaleWord=positive32 ∧
    FP.add .ieeeValue positive32 inf32=nan32 := by decide +kernel

theorem zero_case_gradient :
    FP.sub .ieeeValue nan32 zero32=nan32 := by
  decide +kernel

theorem one_is_one : oneBF=one16 := by decide +kernel

#axiomsClean qk_visible
#axiomsClean qk_future
#axiomsClean future_key_masked
end
end VeriTile.Triton.FP.KVCacheDecode
