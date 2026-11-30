import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original0Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original1Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original2Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.MatrixOriginal3Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original4Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original5Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original6Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original7Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original8Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original9Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original10Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original11Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original12Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original13Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original14Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original15Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original16Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original17Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original18Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original19Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original20Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original21Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original22Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original23Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original24Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original25Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original26Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original27Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original28Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original29Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original30Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original31Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.MatrixOriginal32Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original33Step

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep resultOfRun)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 27000000
attribute [local irreducible] List.finRange TileShape.allIndices


structure Reference (rest : Algebra Word) (b : RegionName → Nat) (seed : State Word) where
  s0 : State Word
  step0 : WriteStep (model rest) b original0.surfaceBody "vmul" 65536 seed s0
  s1 : State Word
  step1 : WriteStep (model rest) b original1.surfaceBody "vgt" 320 s0 s1
  s2 : State Word
  step2 : WriteStep (model rest) b original2.surfaceBody "vto_copy" 320 s1 s2
  s3 : State Word
  step3 : WriteStep (model rest) b original3.surfaceBody "vmm" 327680 s2 s3
  s4 : State Word
  step4 : WriteStep (model rest) b original4.surfaceBody "vto_copy_1" 327680 s3 s4
  s5 : State Word
  step5 : WriteStep (model rest) b original5.surfaceBody "vmax_1_value" 320 s4 s5
  s6 : State Word
  step6 : WriteStep (model rest) b original6.surfaceBody "vmax_1_index" 320 s5 s6
  s7 : State Word
  step7 : WriteStep (model rest) b original7.surfaceBody "vsub" 327680 s6 s7
  s8 : State Word
  step8 : WriteStep (model rest) b original8.surfaceBody "vexp" 327680 s7 s8
  s9 : State Word
  step9 : WriteStep (model rest) b original9.surfaceBody "vsum_1" 320 s8 s9
  s10 : State Word
  step10 : WriteStep (model rest) b original10.surfaceBody "vto_copy_2" 1 s9 s10
  s11 : State Word
  step11 : WriteStep (model rest) b original11.surfaceBody "vmul_2" 320 s10 s11
  s12 : State Word
  step12 : WriteStep (model rest) b original12.surfaceBody "vneg_1" 320 s11 s12
  s13 : State Word
  step13 : WriteStep (model rest) b original13.surfaceBody "vneg_2" 320 s12 s13
  s14 : State Word
  step14 : WriteStep (model rest) b original14.surfaceBody "vsub_3" 327680 s13 s14
  s15 : State Word
  step15 : WriteStep (model rest) b original15.surfaceBody "vexp_1" 327680 s14 s15
  s16 : State Word
  step16 : WriteStep (model rest) b original16.surfaceBody "vdiv" 320 s15 s16
  s17 : State Word
  step17 : WriteStep (model rest) b original17.surfaceBody "vmul_3" 327680 s16 s17
  s18 : State Word
  step18 : WriteStep (model rest) b original18.surfaceBody "vneg_3" 327680 s17 s18
  s19 : State Word
  step19 : WriteStep (model rest) b original19.surfaceBody "vsum_4" 320 s18 s19
  s20 : State Word
  step20 : WriteStep (model rest) b original20.surfaceBody "vadd" 320 s19 s20
  s21 : State Word
  step21 : WriteStep (model rest) b original21.surfaceBody "vneg_4" 327680 s20 s21
  s22 : State Word
  step22 : WriteStep (model rest) b original22.surfaceBody "vscatter_add" 320 s21 s22
  s23 : State Word
  step23 : WriteStep (model rest) b original23.surfaceBody "vgather_1" 320 s22 s23
  s24 : State Word
  step24 : WriteStep (model rest) b original24.surfaceBody "vadd_1" 320 s23 s24
  s25 : State Word
  step25 : WriteStep (model rest) b original25.surfaceBody "vadd_2" 327680 s24 s25
  s26 : State Word
  step26 : WriteStep (model rest) b original26.surfaceBody "vscatter" 327680 s25 s26
  s27 : State Word
  step27 : WriteStep (model rest) b original27.surfaceBody "vgather_2" 320 s26 s27
  s28 : State Word
  step28 : WriteStep (model rest) b original28.surfaceBody "vadd_3" 320 s27 s28
  s29 : State Word
  step29 : WriteStep (model rest) b original29.surfaceBody "vadd_4" 327680 s28 s29
  s30 : State Word
  step30 : WriteStep (model rest) b original30.surfaceBody "vscatter_1" 327680 s29 s30
  s31 : State Word
  step31 : WriteStep (model rest) b original31.surfaceBody "vto_copy_3" 327680 s30 s31
  s32 : State Word
  step32 : WriteStep (model rest) b original32.surfaceBody "vmm_1" 20480 s31 s32
  s33 : State Word
  step33 : WriteStep (model rest) b original33.surfaceBody "out" 20480 s32 s33

theorem referenceExists (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (seed : State Word) : Nonempty (Reference rest b seed) := by
  obtain ⟨s0,t0⟩ := stepOriginal0 rest b fit seed
  obtain ⟨s1,t1⟩ := stepOriginal1 rest b fit s0
  obtain ⟨s2,t2⟩ := stepOriginal2 rest b fit s1
  let s3 := resultOriginal3At rest 320 1024 s2
  have t3 := matrixStepOriginal3 rest b fit s2
  obtain ⟨s4,t4⟩ := stepOriginal4 rest b fit s3
  obtain ⟨s5,t5⟩ := stepOriginal5 rest b fit s4
  obtain ⟨s6,t6⟩ := stepOriginal6 rest b fit s5
  obtain ⟨s7,t7⟩ := stepOriginal7 rest b fit s6
  obtain ⟨s8,t8⟩ := stepOriginal8 rest b fit s7
  obtain ⟨s9,t9⟩ := stepOriginal9 rest b fit s8
  obtain ⟨s10,t10⟩ := stepOriginal10 rest b fit s9
  obtain ⟨s11,t11⟩ := stepOriginal11 rest b fit s10
  obtain ⟨s12,t12⟩ := stepOriginal12 rest b fit s11
  obtain ⟨s13,t13⟩ := stepOriginal13 rest b fit s12
  obtain ⟨s14,t14⟩ := stepOriginal14 rest b fit s13
  obtain ⟨s15,t15⟩ := stepOriginal15 rest b fit s14
  obtain ⟨s16,t16⟩ := stepOriginal16 rest b fit s15
  obtain ⟨s17,t17⟩ := stepOriginal17 rest b fit s16
  obtain ⟨s18,t18⟩ := stepOriginal18 rest b fit s17
  obtain ⟨s19,t19⟩ := stepOriginal19 rest b fit s18
  obtain ⟨s20,t20⟩ := stepOriginal20 rest b fit s19
  obtain ⟨s21,t21⟩ := stepOriginal21 rest b fit s20
  obtain ⟨s22,t22⟩ := stepOriginal22 rest b fit s21
  obtain ⟨s23,t23⟩ := stepOriginal23 rest b fit s22
  obtain ⟨s24,t24⟩ := stepOriginal24 rest b fit s23
  obtain ⟨s25,t25⟩ := stepOriginal25 rest b fit s24
  obtain ⟨s26,t26⟩ := stepOriginal26 rest b fit s25
  obtain ⟨s27,t27⟩ := stepOriginal27 rest b fit s26
  obtain ⟨s28,t28⟩ := stepOriginal28 rest b fit s27
  obtain ⟨s29,t29⟩ := stepOriginal29 rest b fit s28
  obtain ⟨s30,t30⟩ := stepOriginal30 rest b fit s29
  obtain ⟨s31,t31⟩ := stepOriginal31 rest b fit s30
  let s32 := resultOriginal32At rest 320 64 s31
  have t32 := matrixStepOriginal32 rest b fit s31
  obtain ⟨s33,t33⟩ := stepOriginal33 rest b fit s32
  exact ⟨⟨s0, t0, s1, t1, s2, t2, s3, t3, s4, t4, s5, t5, s6, t6, s7, t7, s8, t8, s9, t9, s10, t10, s11, t11, s12, t12, s13, t13, s14, t14, s15, t15, s16, t16, s17, t17, s18, t18, s19, t19, s20, t20, s21, t21, s22, t22, s23, t23, s24, t24, s25, t25, s26, t26, s27, t27, s28, t28, s29, t29, s30, t30, s31, t31, s32, t32, s33, t33⟩⟩

def originalWrites : List (RegionName × Nat) := [
  (("vmul":RegionName),65536),
  (("vgt":RegionName),320),
  (("vto_copy":RegionName),320),
  (("vmm":RegionName),327680),
  (("vto_copy_1":RegionName),327680),
  (("vmax_1_value":RegionName),320),
  (("vmax_1_index":RegionName),320),
  (("vsub":RegionName),327680),
  (("vexp":RegionName),327680),
  (("vsum_1":RegionName),320),
  (("vto_copy_2":RegionName),1),
  (("vmul_2":RegionName),320),
  (("vneg_1":RegionName),320),
  (("vneg_2":RegionName),320),
  (("vsub_3":RegionName),327680),
  (("vexp_1":RegionName),327680),
  (("vdiv":RegionName),320),
  (("vmul_3":RegionName),327680),
  (("vneg_3":RegionName),327680),
  (("vsum_4":RegionName),320),
  (("vadd":RegionName),320),
  (("vneg_4":RegionName),327680),
  (("vscatter_add":RegionName),320),
  (("vgather_1":RegionName),320),
  (("vadd_1":RegionName),320),
  (("vadd_2":RegionName),327680),
  (("vscatter":RegionName),327680),
  (("vgather_2":RegionName),320),
  (("vadd_3":RegionName),320),
  (("vadd_4":RegionName),327680),
  (("vscatter_1":RegionName),327680),
  (("vto_copy_3":RegionName),327680),
  (("vmm_1":RegionName),20480),
  (("out":RegionName),20480)]

theorem referenceTrace {rest : Algebra Word} {b : RegionName → Nat} {seed : State Word}
    (ref : Reference rest b seed) :
    Trace (model rest) b VeriTile.Bench.PretrainKernels.local_chunked_lm_loss_dx.Kernels.original.surfaceBody seed ref.s33 := by
  rw [original_source]
  exact ref.step0.trace.concat (ref.step1.trace.concat (ref.step2.trace.concat (ref.step3.trace.concat (ref.step4.trace.concat (ref.step5.trace.concat (ref.step6.trace.concat (ref.step7.trace.concat (ref.step8.trace.concat (ref.step9.trace.concat (ref.step10.trace.concat (ref.step11.trace.concat (ref.step12.trace.concat (ref.step13.trace.concat (ref.step14.trace.concat (ref.step15.trace.concat (ref.step16.trace.concat (ref.step17.trace.concat (ref.step18.trace.concat (ref.step19.trace.concat (ref.step20.trace.concat (ref.step21.trace.concat (ref.step22.trace.concat (ref.step23.trace.concat (ref.step24.trace.concat (ref.step25.trace.concat (ref.step26.trace.concat (ref.step27.trace.concat (ref.step28.trace.concat (ref.step29.trace.concat (ref.step30.trace.concat (ref.step31.trace.concat (ref.step32.trace.concat (ref.step33.trace)))))))))))))))))))))))))))))))))

theorem referenceFrame {rest : Algebra Word} {b : RegionName → Nat} {seed : State Word}
    (ref : Reference rest b seed) (q : RegionName) (i : Nat)
    (outside : FrameOutside originalWrites q i) : ref.s33.mem q i=seed.mem q i := by
  rw [ref.step33.frame q i (outside ("out",20480) (by decide)),
    ref.step32.frame q i (outside ("vmm_1",20480) (by decide)),
    ref.step31.frame q i (outside ("vto_copy_3",327680) (by decide)),
    ref.step30.frame q i (outside ("vscatter_1",327680) (by decide)),
    ref.step29.frame q i (outside ("vadd_4",327680) (by decide)),
    ref.step28.frame q i (outside ("vadd_3",320) (by decide)),
    ref.step27.frame q i (outside ("vgather_2",320) (by decide)),
    ref.step26.frame q i (outside ("vscatter",327680) (by decide)),
    ref.step25.frame q i (outside ("vadd_2",327680) (by decide)),
    ref.step24.frame q i (outside ("vadd_1",320) (by decide)),
    ref.step23.frame q i (outside ("vgather_1",320) (by decide)),
    ref.step22.frame q i (outside ("vscatter_add",320) (by decide)),
    ref.step21.frame q i (outside ("vneg_4",327680) (by decide)),
    ref.step20.frame q i (outside ("vadd",320) (by decide)),
    ref.step19.frame q i (outside ("vsum_4",320) (by decide)),
    ref.step18.frame q i (outside ("vneg_3",327680) (by decide)),
    ref.step17.frame q i (outside ("vmul_3",327680) (by decide)),
    ref.step16.frame q i (outside ("vdiv",320) (by decide)),
    ref.step15.frame q i (outside ("vexp_1",327680) (by decide)),
    ref.step14.frame q i (outside ("vsub_3",327680) (by decide)),
    ref.step13.frame q i (outside ("vneg_2",320) (by decide)),
    ref.step12.frame q i (outside ("vneg_1",320) (by decide)),
    ref.step11.frame q i (outside ("vmul_2",320) (by decide)),
    ref.step10.frame q i (outside ("vto_copy_2",1) (by decide)),
    ref.step9.frame q i (outside ("vsum_1",320) (by decide)),
    ref.step8.frame q i (outside ("vexp",327680) (by decide)),
    ref.step7.frame q i (outside ("vsub",327680) (by decide)),
    ref.step6.frame q i (outside ("vmax_1_index",320) (by decide)),
    ref.step5.frame q i (outside ("vmax_1_value",320) (by decide)),
    ref.step4.frame q i (outside ("vto_copy_1",327680) (by decide)),
    ref.step3.frame q i (outside ("vmm",327680) (by decide)),
    ref.step2.frame q i (outside ("vto_copy",320) (by decide)),
    ref.step1.frame q i (outside ("vgt",320) (by decide)),
    ref.step0.frame q i (outside ("vmul",65536) (by decide))]

#axiomsClean referenceExists
#axiomsClean referenceTrace
#axiomsClean referenceFrame
end
end VeriTile.Triton.FP.ChunkedLM.DX
