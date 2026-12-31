module

public import SigmaModel.Proofs.Pin.Inputs.Score
public import SigmaModel.Proofs.Pin.Inputs.Counts
public import SigmaModel.Proofs.Pin.Inputs.MomentTools

/-! The Hölder estimate for the recentering contractions in L4696 and L4705–L4707. -/

public section

namespace SigmaModel.PinInputs

open MeasureTheory
open scoped Matrix ENNReal

variable {n L J : ℕ} [NeZero L] {X : TorusChain} {R : PinRun n L}
variable {k : Fin (J+1)} {φ : ℝ → ℝ} {ρ H₀ : ℝ}
variable (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
local notation "law" => R.law X J

theorem tensor_coord_moment (H : SmoothData (X := X) R k)
    (hA : ∀ a, PinSmooth (fun q => A (X.pinHistory q) a)) (i : Fin J) (hi : i.val < k.val)
    (p : ℝ) [IsFiniteMeasure law] (a b : LiftLabel (X.Grp i) n) :
    eLpNorm (fun q => R.tensor X k A i q a b) (ENNReal.ofReal p) law ≤
      eLpNorm (fun q => pinBlock (R.tensor X k A i q) a.1 b.1) (ENNReal.ofReal p) law :=
  eLpNorm_mono (p := ENNReal.ofReal p)
    ((tensor_smooth A H hA i hi a b).history_memLp law (ENNReal.ofReal p)).aestronglyMeasurable
    (fun q => PiLp.norm_apply_le (pinBlock (R.tensor X k A i q) a.1 b.1) (a.2,b.2))

theorem insert_moment (H : KernelData R X k φ ρ H₀)
    (hA : ∀ a, PinSmooth (fun q => A (X.pinHistory q) a))
    (i j : Fin J) (hij : i.val < j.val) (hj : j.val < k.val)
    (p E T : ℝ) (hp : 1 ≤ p) (hE : 0 ≤ E) (hT : 0 ≤ T)
    [IsFiniteMeasure law]
    (hscore : ∀ a, eLpNorm (fun q => X.pinScore R.lift R.grid R.strength R.beta i j q a)
      (ENNReal.ofReal (2*p)) law ≤ ENNReal.ofReal E)
    (htensor : ∀ x y, eLpNorm (fun q => pinBlock (R.tensor X k A j q) x y)
      (ENNReal.ofReal (2*p)) law ≤ ENNReal.ofReal T)
    (b : LiftLabel (X.Grp j) n) :
    eLpNorm (fun q => pinInsert (X.pinScore R.lift R.grid R.strength R.beta i j q)
      (R.tensor X k A j q) b) (ENNReal.ofReal p) law ≤
      ENNReal.ofReal (49 * Real.log (R.lift j).strength^26 *
        Fintype.card (Bg.RotPlane n) * E * T) := by
  classical
  obtain ⟨G,hG,hzero⟩ := partner_count H hj A
  let F := (G b.1).product (Finset.univ : Finset (Bg.RotPlane n))
  let s := fun a q => X.pinScore R.lift R.grid R.strength R.beta i j q a
  let C := fun a q => R.tensor X k A j q a b
  have hsm (a : LiftLabel (X.Grp j) n) : MemLp (s a) (ENNReal.ofReal (2*p)) law :=
    (score_smooth H.toSmoothData i j hij hj.le a).history_memLp law _
  have hcm (a : LiftLabel (X.Grp j) n) : MemLp (C a) (ENNReal.ofReal (2*p)) law :=
    (tensor_smooth A H.toSmoothData hA j hj a b).history_memLp law _
  have hnorm (a : LiftLabel (X.Grp j) n) : eLpNorm (fun q => s a q*C a q)
      (ENNReal.ofReal p) law ≤ ENNReal.ofReal (E*T) := by
    refine (holder_two (by linarith : 0 < p) (hsm a) (hcm a)).trans ?_
    rw [ENNReal.ofReal_mul hE]
    exact mul_le_mul' (hscore a)
      ((tensor_coord_moment A H.toSmoothData hA j hj (2*p) a b).trans (htensor _ _))
  have he (q : X.LocHistory J n) :
      pinInsert (X.pinScore R.lift R.grid R.strength R.beta i j q)
        (R.tensor X k A j q) b = ∑ a ∈ F, s a q * C a q := by
    unfold pinInsert
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    have ha' : a.1 ∉ G b.1 := fun hh => ha (Finset.mem_product.mpr ⟨hh,Finset.mem_univ _⟩)
    have hz : C a q = 0 := by
      change R.tensor X k A j q a b = 0
      have halt : PinAlternating (R.tensor X k A j q) :=
        pinLocal_alternating (H.patch j hj) _ _ _ _
      rw [halt a b]
      rw [hzero b.1 a.1 ha' q b.2 a.2, neg_zero]
    change s a q * C a q = 0
    rw [hz,mul_zero]
  simp_rw [he]
  refine (sum_moment_le F (fun a q => s a q*C a q) hp).trans ?_
  calc
    _ ≤ ∑ a ∈ F, ENNReal.ofReal (E*T) :=
      Finset.sum_le_sum fun a _ => hnorm a
    _ = ENNReal.ofReal ((F.card : ℝ)*(E*T)) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity : 0 ≤ (F.card : ℝ)),
        ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hc : (F.card : ℝ) ≤ 49 * Real.log (R.lift j).strength^26 *
          Fintype.card (Bg.RotPlane n) := by
        dsimp [F]
        rw [Finset.card_product, Finset.card_univ, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (hG b.1) (by positivity)
      calc
        _ ≤ (49 * Real.log (R.lift j).strength^26 *
            Fintype.card (Bg.RotPlane n))*(E*T) :=
          mul_le_mul_of_nonneg_right hc (mul_nonneg hE hT)
        _ = _ := by ring

theorem product_moment (H : KernelData R X k φ ρ H₀) (hL : 0 < L)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hH₀ : 0 ≤ H₀)
    (i j : ℕ) (hij : i < j) (hj : j ≤ k.val) (p V : ℝ) (hp : 1 ≤ p) (hV : 0 ≤ V)
    [IsFiniteMeasure law]
    (f : X.LocHistory J n → LiftLabel (X.Grp j) n → ℝ)
    (hf : ∀ b, MemLp (fun q => f q b) (ENNReal.ofReal p) law)
    (hnorm : ∀ b, eLpNorm (fun q => f q b) (ENNReal.ofReal p) law ≤ ENNReal.ofReal V)
    (a : LiftLabel (X.Grp i) n) :
    eLpNorm (fun q => (X.pinProduct R.lift i j q *ᵥ f q) a) (ENNReal.ofReal p) law ≤
      ENNReal.ofReal ((Fintype.card (Bg.RotPlane n)+1 : ℝ)*(1+2*H₀/(1-ρ))*V) := by
  obtain ⟨W,hW,hrow,hentry⟩ := product_majorant H hL hρ hρ' hH₀ i j hij hj
  unfold Matrix.mulVec dotProduct
  refine (weighted_moment_le (μ := law) Finset.univ
    (fun b q => X.pinProduct R.lift i j q a b) (fun b q => f q b) (W a) hp
    (fun b _ => hW a b) (fun b _ q => hentry q a b)
    (fun b _ => by
      have hc : Continuous (fun q : X.LocHistory J n => X.pinProduct R.lift i j q a b) :=
        (product_smooth H.toSmoothData i j hj a b).history_continuous
      exact hc.aestronglyMeasurable.mul (hf b).aestronglyMeasurable)).trans ?_
  calc
    _ ≤ ∑ b, ENNReal.ofReal (W a b) * ENNReal.ofReal V :=
      Finset.sum_le_sum fun b _ => mul_le_mul' le_rfl (hnorm b)
    _ = ENNReal.ofReal (∑ b, W a b * V) := by
      simp_rw [← ENNReal.ofReal_mul (hW a _)]
      rw [ENNReal.ofReal_sum_of_nonneg]
      exact fun b _ => mul_nonneg (hW a b) hV
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hrow a) hV)

theorem growth_tensor_moment (B : ℕ → ℝ) (p C : ℝ)
    (hB : ∀ i ≤ k.val, 0 < B i)
    (hG : PinGrowthAt R X B k A p C) (i : Fin J) (hi : i.val < k.val)
    (x y : X.Grp i) :
    eLpNorm (fun q => pinBlock (R.tensor X k A i q) x y) (ENNReal.ofReal p) law ≤
      ENNReal.ofReal (C / B i * (B i / B k)^C) := by
  have h := hG i hi
  let v := eLpNorm (fun q => pinBlock (R.tensor X k A i q) x y) (ENNReal.ofReal p) law
  have h1 : v ≤ pinSup law p (fun (z : X.Grp i × X.Grp i) q =>
      pinBlock (R.tensor X k A i q) z.1 z.2) :=
    le_pinSup law p (fun (z : X.Grp i × X.Grp i) q =>
      pinBlock (R.tensor X k A i q) z.1 z.2) (x,y)
  have h0 : ENNReal.ofReal (B i) *
      pinSup law p (fun (z : X.Grp i × X.Grp i) q =>
        pinBlock (R.tensor X k A i q) z.1 z.2) ≤ ENNReal.ofReal (C*(B i/B k)^C) :=
    (le_add_of_nonneg_left bot_le).trans h
  have h2 : ENNReal.ofReal (B i)*v ≤ ENNReal.ofReal (C*(B i/B k)^C) :=
    (mul_le_mul' le_rfl h1).trans h0
  have hp : 0 < B i := hB i hi.le
  have hpos : ENNReal.ofReal (B i) ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [div_mul_eq_mul_div, ENNReal.ofReal_div_of_pos hp]
  apply (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top)).mpr
  rwa [mul_comm]

/-- Summation of recentered terms after their partner estimate and the uniform copy row bound. -/
theorem total_error_scalar (H : KernelData R X k φ ρ H₀)
    (hA : ∀ a, PinSmooth (fun q => A (X.pinHistory q) a))
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hH : 0 ≤ H₀)
    (i : Fin J) (_hi : i.val < k.val) (p E V : ℝ) (hp : 1 ≤ p) (hE : 0 ≤ E) (hV : 0 ≤ V)
    [IsFiniteMeasure law]
    (hs : ∀ a, eLpNorm (fun q => R.stepError X k A i q a) (ENNReal.ofReal p) law ≤
      ENNReal.ofReal E)
    (hc : ∀ j : Fin J, i.val < j.val → j.val < k.val → ∀ a,
      eLpNorm (fun q => pinInsert (X.pinScore R.lift R.grid R.strength R.beta i j q)
        (R.tensor X k A j q) a) (ENNReal.ofReal p) law ≤ ENNReal.ofReal V)
    (a : LiftLabel (X.Grp i) n) :
    eLpNorm (fun q => R.error X k A i q a) (ENNReal.ofReal p) law ≤
      ENNReal.ofReal (E + (k.val-i.val : ℕ) *
        ((Fintype.card (Bg.RotPlane n)+1 : ℝ)*(1+2*H₀/(1-ρ))*V)) := by
  classical
  let F := Finset.univ.filter fun j : Fin J => i.val < j.val ∧ j.val < k.val
  let C := (Fintype.card (Bg.RotPlane n)+1 : ℝ)*(1+2*H₀/(1-ρ))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let f (j : Fin J) (q : X.LocHistory J n) :=
    pinInsert (X.pinScore R.lift R.grid R.strength R.beta i j q) (R.tensor X k A j q)
  let e (j : Fin J) (q : X.LocHistory J n) := (X.pinProduct R.lift i.val j.val q *ᵥ f j q) a
  have he : (fun q => R.error X k A i q a) = (fun q => R.stepError X k A i q a) -
      (∑ j ∈ F, e j) := by
    funext q
    unfold PinRun.error TorusChain.pinError
    simp only [Pi.sub_apply, Finset.sum_apply, F, Finset.sum_filter, e, f]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    split <;> rfl
  have hf (j : Fin J) (hj : j ∈ F) (b : LiftLabel (X.Grp j) n) :
      MemLp (fun q => f j q b) (ENNReal.ofReal p) law := by
    obtain ⟨hij,hjk⟩ := (Finset.mem_filter.mp hj).2
    have hsm : PinSmooth (fun q : Config (X.PinSite J) n => f j (X.pinHistory q) b) :=
      PinSmooth.sum fun c => (score_smooth H.toSmoothData i j hij hjk.le c).mul
        (tensor_smooth A H.toSmoothData hA j hjk c b)
    exact hsm.history_memLp law _
  have hm (j : Fin J) (hj : j ∈ F) :
      eLpNorm (e j) (ENNReal.ofReal p) law ≤ ENNReal.ofReal (C*V) := by
    obtain ⟨hij,hjk⟩ := (Finset.mem_filter.mp hj).2
    exact product_moment H hL hρ hρ' hH i j hij hjk.le p V hp hV (f j)
      (hf j hj) (hc j hij hjk) a
  have hcard : F.card ≤ k.val-i.val := by
    let G := F.map Fin.valEmbedding
    have hsub : G ⊆ Finset.Ico i.val k.val := by
      intro l hl
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hl
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2.1.le,(Finset.mem_filter.mp hj).2.2⟩
    have h := Finset.card_le_card hsub
    simpa [G, Nat.card_Ico] using h
  rw [he]
  calc
    _ ≤ eLpNorm (fun q => R.stepError X k A i q a) (ENNReal.ofReal p) law +
        eLpNorm (∑ j ∈ F, e j) (ENNReal.ofReal p) law :=
      eLpNorm_sub_le (ENNReal.one_le_ofReal.mpr hp)
    _ ≤ ENNReal.ofReal E + ∑ j ∈ F, eLpNorm (e j) (ENNReal.ofReal p) law :=
      add_le_add (hs a) (eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp))
    _ ≤ ENNReal.ofReal E + ∑ j ∈ F, ENNReal.ofReal (C*V) :=
      add_le_add_right (Finset.sum_le_sum hm) _
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (F.card:ℝ)),
        ← ENNReal.ofReal_add hE (by positivity)]
      exact ENNReal.ofReal_le_ofReal (add_le_add_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : (F.card : ℝ) ≤ (k.val-i.val : ℕ))
          (mul_nonneg hC hV)) _)

end SigmaModel.PinInputs



