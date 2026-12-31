module

public import YMFlow.M2.Proofs.GraphsTorus.PerInvOps
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Resolvent.Resolvent08

/-!
# GraphsTorus: linearity of the periodisation, of the trace, of the join and of the substitution

All sums are `tsum`s; they are linear where they converge absolutely: the periodisation of kernels which are
invariant under the periods with a finite norm (`Good`, x.heatops `PerNorm`), the trace, join and substitution under
the summability conjuncts of x.heatops.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GraphsTorus

open YMFlow YMFlow.M2

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

/-- A kernel invariant under the periods with a finite norm at the rate `r`. -/
def Good (b : ℕ) (Lc Lf : ℕ+) (r : ℝ) {d : ℕ} (F : MKern (FineZ b) (Link ℤ) N d) : Prop :=
  PerInv b Lc Lf F ∧ kernANorm (posZ b) r F ≠ ⊤

theorem good_summable (hO : HeatOps.Stmt N) (hL : (Lf : ℕ) = b * Lc) {r : ℝ} (hr : 0 ≤ r) {d : ℕ}
    {F : MKern (FineZ b) (Link ℤ) N d} (hF : Good b Lc Lf r F) (s : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N) :
    Summable fun s' : liftsT b Lc Lf s => F s'.1 :=
  ((hO.2.2.2.2.2.1 b Lc Lf r d F hL hr hF.1).2 hF.2 s).of_abs

theorem perMK_add (hO : HeatOps.Stmt N) (hL : (Lf : ℕ) = b * Lc) {r : ℝ} (hr : 0 ≤ r) {d : ℕ}
    {F G : MKern (FineZ b) (Link ℤ) N d} (hF : Good b Lc Lf r F) (hG : Good b Lc Lf r G) :
    perMK b Lc Lf (fun u => F u + G u) = fun s => perMK b Lc Lf F s + perMK b Lc Lf G s := by
  funext s
  exact (good_summable hO hL hr hF s).tsum_add (good_summable hO hL hr hG s)

theorem perMK_sub (hO : HeatOps.Stmt N) (hL : (Lf : ℕ) = b * Lc) {r : ℝ} (hr : 0 ≤ r) {d : ℕ}
    {F G : MKern (FineZ b) (Link ℤ) N d} (hF : Good b Lc Lf r F) (hG : Good b Lc Lf r G) :
    perMK b Lc Lf (fun u => F u - G u) = fun s => perMK b Lc Lf F s - perMK b Lc Lf G s := by
  funext s
  exact (good_summable hO hL hr hF s).tsum_sub (good_summable hO hL hr hG s)

theorem perMK_smul {d : ℕ} (c : ℝ) (F : MKern (FineZ b) (Link ℤ) N d) :
    perMK b Lc Lf (fun u => c * F u) = fun s => c * perMK b Lc Lf F s := by
  funext s
  exact tsum_mul_left

theorem perMK_sum (hO : HeatOps.Stmt N) (hL : (Lf : ℕ) = b * Lc) {r : ℝ} (hr : 0 ≤ r) {d : ℕ} {ι : Type}
    (S : Finset ι) {F : ι → MKern (FineZ b) (Link ℤ) N d} (hF : ∀ i ∈ S, Good b Lc Lf r (F i)) :
    perMK b Lc Lf (fun u => ∑ i ∈ S, F i u) = fun s => ∑ i ∈ S, perMK b Lc Lf (F i) s := by
  funext s
  exact Summable.tsum_finsetSum fun i hi => good_summable hO hL hr (hF i hi) s

theorem perMK_zero {d : ℕ} : perMK b Lc Lf (0 : MKern (FineZ b) (Link ℤ) N d) = 0 := by
  funext s; simp [perMK]

theorem good_comb {r : ℝ} (hL : (Lf : ℕ) = b * Lc) {d : ℕ} {F G : MKern (FineZ b) (Link ℤ) N d}
    (hF : Good b Lc Lf r F) (hG : Good b Lc Lf r G) (x y : ℝ) :
    Good b Lc Lf r (fun u => x * F u + y * G u) := by
  refine ⟨perInv_comb hL hF.1 hG.1 (fun p q => x * p + y * q), ?_⟩
  refine ne_top_of_le_ne_top ?_ (Lib.Resolvent.kernANorm_le_comb (posZ b) r (G := F) (H := G) ‖x‖ₑ ‖y‖ₑ
    fun s => by simpa [enorm_mul] using enorm_add_le (x * F s) (y * G s))
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top enorm_ne_top hF.2, ENNReal.mul_ne_top enorm_ne_top hG.2⟩

theorem good_sub {r : ℝ} (hL : (Lf : ℕ) = b * Lc) {d : ℕ} {F G : MKern (FineZ b) (Link ℤ) N d}
    (hF : Good b Lc Lf r F) (hG : Good b Lc Lf r G) : Good b Lc Lf r (fun u => F u - G u) := by
  have := good_comb hL hF hG 1 (-1)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at this
  exact this

theorem good_smul {r : ℝ} (hL : (Lf : ℕ) = b * Lc) {d : ℕ} {F : MKern (FineZ b) (Link ℤ) N d}
    (hF : Good b Lc Lf r F) (x : ℝ) : Good b Lc Lf r (fun u => x * F u) := by
  have := good_comb hL hF hF x 0
  simp only [zero_mul, add_zero] at this
  exact this

theorem good_sum {r : ℝ} (hL : (Lf : ℕ) = b * Lc) {d : ℕ} {ι : Type} (S : Finset ι)
    {F : ι → MKern (FineZ b) (Link ℤ) N d} (hF : ∀ i ∈ S, Good b Lc Lf r (F i)) :
    Good b Lc Lf r (fun u => ∑ i ∈ S, F i u) := by
  refine ⟨perInv_fsum hL S fun i hi => (hF i hi).1, ?_⟩
  refine ne_top_of_le_ne_top ?_ (Lib.Resolvent.kernANorm_sum_le (posZ b) r S F)
  exact (ENNReal.sum_ne_top).2 fun i hi => (hF i hi).2

theorem good_zero {r : ℝ} (hL : (Lf : ℕ) = b * Lc) {d : ℕ} : Good b Lc Lf r (0 : MKern (FineZ b) (Link ℤ) N d) :=
  ⟨perInv_zero hL, by rw [Lib.Resolvent.kernANorm_zero]; exact ENNReal.zero_ne_top⟩

/-! ## Linearity of the trace, the join and the substitution (generic index types) -/

variable {Fi Co : Type}

theorem substJ_sub [DecidableEq Co] (J : Fi → Co → ℝ) {d : ℕ} {F G : MKern Fi Co N d}
    (s : Fin d → Co × LieIdx N) (hF : MKern.SubstSummable J F s) (hG : MKern.SubstSummable J G s) :
    MKern.substJ J (fun u => F u - G u) s = MKern.substJ J F s - MKern.substJ J G s := by
  simp only [MKern.substJ]
  rw [← hF.of_abs.tsum_sub hG.of_abs]
  refine tsum_congr fun e => ?_
  simp only [substTerm]; ring

end YMFlow.M2.Proofs.GraphsTorus
