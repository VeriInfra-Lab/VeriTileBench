import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Words

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
noncomputable section
set_option maxRecDepth 13000
set_option maxHeartbeats 14000000

def chunk96 : FP.Value .fp32 := FP.Value.ofBits .fp32 0x44265ae9

def chunk32 : FP.Value .fp32 := FP.Value.ofBits .fp32 0x435dce9f

def originalWord : FP.Value .fp32 := FP.Value.ofBits .fp32 0x450aa131

def candidateWord : FP.Value .fp32 := FP.Value.ofBits .fp32 0x450aa119

theorem addThrough16 : repeatedSum logVocab 16 zero32 = (FP.Value.ofBits .fp32 0x42ddce9f) := by decide +kernel
theorem addThrough32 : repeatedSum logVocab 16 (FP.Value.ofBits .fp32 0x42ddce9f) = chunk32 := by decide +kernel
theorem addThrough48 : repeatedSum logVocab 16 chunk32 = (FP.Value.ofBits .fp32 0x43a65af2) := by decide +kernel
theorem addThrough64 : repeatedSum logVocab 16 (FP.Value.ofBits .fp32 0x43a65af2) = (FP.Value.ofBits .fp32 0x43ddce92) := by decide +kernel
theorem addThrough80 : repeatedSum logVocab 16 (FP.Value.ofBits .fp32 0x43ddce92) = (FP.Value.ofBits .fp32 0x440aa119) := by decide +kernel
theorem addThrough96 : repeatedSum logVocab 16 (FP.Value.ofBits .fp32 0x440aa119) = chunk96 := by decide +kernel
theorem addThrough112 : repeatedSum logVocab 16 chunk96 = (FP.Value.ofBits .fp32 0x444214b9) := by decide +kernel
theorem addThrough128 : repeatedSum logVocab 16 (FP.Value.ofBits .fp32 0x444214b9) = (FP.Value.ofBits .fp32 0x445dce89) := by decide +kernel
theorem addThrough144 : repeatedSum logVocab 16 (FP.Value.ofBits .fp32 0x445dce89) = (FP.Value.ofBits .fp32 0x44798859) := by decide +kernel
theorem addThrough160 : repeatedSum logVocab 16 (FP.Value.ofBits .fp32 0x44798859) = (FP.Value.ofBits .fp32 0x448aa11b) := by decide +kernel
theorem addThrough176 : repeatedSum logVocab 16 (FP.Value.ofBits .fp32 0x448aa11b) = (FP.Value.ofBits .fp32 0x44987e0b) := by decide +kernel
theorem addThrough192 : repeatedSum logVocab 16 (FP.Value.ofBits .fp32 0x44987e0b) = (FP.Value.ofBits .fp32 0x44a65afb) := by decide +kernel
theorem addThrough208 : repeatedSum logVocab 16 (FP.Value.ofBits .fp32 0x44a65afb) = (FP.Value.ofBits .fp32 0x44b437eb) := by decide +kernel
theorem addThrough224 : repeatedSum logVocab 16 (FP.Value.ofBits .fp32 0x44b437eb) = (FP.Value.ofBits .fp32 0x44c214db) := by decide +kernel
theorem addThrough240 : repeatedSum logVocab 16 (FP.Value.ofBits .fp32 0x44c214db) = (FP.Value.ofBits .fp32 0x44cff1cb) := by decide +kernel
theorem addThrough256 : repeatedSum logVocab 16 (FP.Value.ofBits .fp32 0x44cff1cb) = (FP.Value.ofBits .fp32 0x44ddcebb) := by decide +kernel
theorem addThrough272 : repeatedSum logVocab 16 (FP.Value.ofBits .fp32 0x44ddcebb) = (FP.Value.ofBits .fp32 0x44ebabab) := by decide +kernel
theorem addThrough288 : repeatedSum logVocab 16 (FP.Value.ofBits .fp32 0x44ebabab) = (FP.Value.ofBits .fp32 0x44f9889b) := by decide +kernel
theorem addThrough304 : repeatedSum logVocab 16 (FP.Value.ofBits .fp32 0x44f9889b) = (FP.Value.ofBits .fp32 0x4503b2c1) := by decide +kernel
theorem addThrough320 : repeatedSum logVocab 16 (FP.Value.ofBits .fp32 0x4503b2c1) = originalWord := by decide +kernel

attribute [local irreducible] repeatedSum in
theorem sum32 : repeatedSum logVocab 32 zero32=chunk32 := by
  calc
    repeatedSum logVocab 32 zero32 =
      repeatedSum logVocab 16 (FP.Value.ofBits .fp32 0x42ddce9f) := by
        rw [show 32=16+16 by rfl,repeatedSum_append,addThrough16]
    _ =
      chunk32 := addThrough32

attribute [local irreducible] repeatedSum in
theorem sum96 : repeatedSum logVocab 96 zero32=chunk96 := by
  calc
    repeatedSum logVocab 96 zero32 =
      repeatedSum logVocab 80 (FP.Value.ofBits .fp32 0x42ddce9f) := by
        rw [show 96=16+80 by rfl,repeatedSum_append,addThrough16]
    _ =
      repeatedSum logVocab 64 chunk32 := by
        rw [show 80=16+64 by rfl,repeatedSum_append,addThrough32]
    _ =
      repeatedSum logVocab 48 (FP.Value.ofBits .fp32 0x43a65af2) := by
        rw [show 64=16+48 by rfl,repeatedSum_append,addThrough48]
    _ =
      repeatedSum logVocab 32 (FP.Value.ofBits .fp32 0x43ddce92) := by
        rw [show 48=16+32 by rfl,repeatedSum_append,addThrough64]
    _ =
      repeatedSum logVocab 16 (FP.Value.ofBits .fp32 0x440aa119) := by
        rw [show 32=16+16 by rfl,repeatedSum_append,addThrough80]
    _ =
      chunk96 := addThrough96

attribute [local irreducible] repeatedSum in
theorem sum320 : repeatedSum logVocab 320 zero32=originalWord := by
  calc
    repeatedSum logVocab 320 zero32 =
      repeatedSum logVocab 304 (FP.Value.ofBits .fp32 0x42ddce9f) := by
        rw [show 320=16+304 by rfl,repeatedSum_append,addThrough16]
    _ =
      repeatedSum logVocab 288 chunk32 := by
        rw [show 304=16+288 by rfl,repeatedSum_append,addThrough32]
    _ =
      repeatedSum logVocab 272 (FP.Value.ofBits .fp32 0x43a65af2) := by
        rw [show 288=16+272 by rfl,repeatedSum_append,addThrough48]
    _ =
      repeatedSum logVocab 256 (FP.Value.ofBits .fp32 0x43ddce92) := by
        rw [show 272=16+256 by rfl,repeatedSum_append,addThrough64]
    _ =
      repeatedSum logVocab 240 (FP.Value.ofBits .fp32 0x440aa119) := by
        rw [show 256=16+240 by rfl,repeatedSum_append,addThrough80]
    _ =
      repeatedSum logVocab 224 chunk96 := by
        rw [show 240=16+224 by rfl,repeatedSum_append,addThrough96]
    _ =
      repeatedSum logVocab 208 (FP.Value.ofBits .fp32 0x444214b9) := by
        rw [show 224=16+208 by rfl,repeatedSum_append,addThrough112]
    _ =
      repeatedSum logVocab 192 (FP.Value.ofBits .fp32 0x445dce89) := by
        rw [show 208=16+192 by rfl,repeatedSum_append,addThrough128]
    _ =
      repeatedSum logVocab 176 (FP.Value.ofBits .fp32 0x44798859) := by
        rw [show 192=16+176 by rfl,repeatedSum_append,addThrough144]
    _ =
      repeatedSum logVocab 160 (FP.Value.ofBits .fp32 0x448aa11b) := by
        rw [show 176=16+160 by rfl,repeatedSum_append,addThrough160]
    _ =
      repeatedSum logVocab 144 (FP.Value.ofBits .fp32 0x44987e0b) := by
        rw [show 160=16+144 by rfl,repeatedSum_append,addThrough176]
    _ =
      repeatedSum logVocab 128 (FP.Value.ofBits .fp32 0x44a65afb) := by
        rw [show 144=16+128 by rfl,repeatedSum_append,addThrough192]
    _ =
      repeatedSum logVocab 112 (FP.Value.ofBits .fp32 0x44b437eb) := by
        rw [show 128=16+112 by rfl,repeatedSum_append,addThrough208]
    _ =
      repeatedSum logVocab 96 (FP.Value.ofBits .fp32 0x44c214db) := by
        rw [show 112=16+96 by rfl,repeatedSum_append,addThrough224]
    _ =
      repeatedSum logVocab 80 (FP.Value.ofBits .fp32 0x44cff1cb) := by
        rw [show 96=16+80 by rfl,repeatedSum_append,addThrough240]
    _ =
      repeatedSum logVocab 64 (FP.Value.ofBits .fp32 0x44ddcebb) := by
        rw [show 80=16+64 by rfl,repeatedSum_append,addThrough256]
    _ =
      repeatedSum logVocab 48 (FP.Value.ofBits .fp32 0x44ebabab) := by
        rw [show 64=16+48 by rfl,repeatedSum_append,addThrough272]
    _ =
      repeatedSum logVocab 32 (FP.Value.ofBits .fp32 0x44f9889b) := by
        rw [show 48=16+32 by rfl,repeatedSum_append,addThrough288]
    _ =
      repeatedSum logVocab 16 (FP.Value.ofBits .fp32 0x4503b2c1) := by
        rw [show 32=16+16 by rfl,repeatedSum_append,addThrough304]
    _ =
      originalWord := addThrough320

theorem merge_sums :
    FP.add .ieeeValue (FP.add .ieeeValue (FP.add .ieeeValue chunk96 chunk96) chunk96) chunk32=candidateWord := by
  decide +kernel

theorem sums_differ : originalWord ≠ candidateWord := by decide +kernel

#axiomsClean sum32
#axiomsClean sum96
#axiomsClean sum320
#axiomsClean merge_sums
#axiomsClean sums_differ
end
end VeriTile.Triton.FP.ChunkedLM
