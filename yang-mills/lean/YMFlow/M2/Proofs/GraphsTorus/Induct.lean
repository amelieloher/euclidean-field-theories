module

public import YMFlow.M2.Proofs.GraphsTorus.Err
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Resolvent.Resolvent08
import YMFlow.Lib.Taylor.Taylor27

/-!
# GraphsTorus: the torus recursion is the periodisation of a recursion on `ℤ⁴` close to the heat recursion

Part (iv): by induction on the time `k`, every torus kernel `U^Λ_{j,k,d}` (`1 ≤ j ≤ n`, `d ≥ 1`) is `P_L W`
for a kernel `W` on `ℤ⁴`, invariant under the periods, with `‖W - U_{j,k,d}‖_r ≤ e_k ε`, `ε = e^{-r L_f/2}` (the
trace error enters through `‖tr_{perErr} U‖_r ≤ E_k ε`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GraphsTorus

open YMFlow YMFlow.M2

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}
variable {c₀ C₀ r g gE m : ℝ} {Γ J : Link ℤ → Link ℤ → ℝ} {ΓT : Link (Torus Lf) → Link (Torus Lf) → ℝ}
  {JT : Link (Torus Lf) → Link (Torus Lc) → ℝ}

/-- One term of the difference of the quadratic terms. -/
theorem quadTerm_err (X : Ctx N b Lc Lf c₀ C₀ r g gE m Γ J ΓT JT) {Y : ℕ → (d : ℕ) → MKern (FineZ b) (Link ℤ) N d}
    {n j k d : ℕ} (hjn : j ≤ n) (hd : 1 ≤ d) (hdn : d ≤ n + 2)
    (Wf : ℕ → ℕ → (d : ℕ) → MKern (FineZ b) (Link ℤ) N d) {R B : ℝ} (hR0 : 0 ≤ R) (hB0 : 0 ≤ B)
    (hW : ∀ a ≤ k, ∀ i, 1 ≤ i → i ≤ n → ∀ d', 1 ≤ d' → kernANorm (posZ b) r (Wf a i d') ≠ ⊤ ∧
      kernANorm (posZ b) r (fun u => Wf a i d' u - heatU (gamF b Γ) Y i a d' u) ≤ ENNReal.ofReal R)
    (hU : ∀ a ≤ k, ∀ i, 1 ≤ i → i ≤ n → ∀ d', kernANorm (posZ b) r (heatU (gamF b Γ) Y i a d') ≤ ENNReal.ofReal B)
    (i : Fin j) (a : Fin (k + 1)) (p : Fin (d + 1)) :
    kernANorm (posZ b) r (fun u => quadTermZ b Γ Wf j k d i a p u -
        quadTermZ b Γ (fun a i => heatU (gamF b Γ) Y i a) j k d i a p u) ≤
      ENNReal.ofReal (((n : ℝ) + 3) ^ 2 * m * (R * (2 * B + R))) := by
  by_cases hi : 1 ≤ (i : ℕ)
  · simp only [quadTermZ, dif_pos hi]
    have w1 := hW a (by omega) i hi (by omega) (p + 1) (by omega)
    have w2 := hW (k - a) (by omega) (j - i) (by omega) (by omega) (d - p + 1) (by omega)
    have u1 := hU a (by omega) i hi (by omega) (p + 1)
    have u2 := hU (k - a) (by omega) (j - i) (by omega) (by omega) (d - p + 1)
    rw [bilin_sub X _ hd w1.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top u1) w2.1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top u2)]
    have hw2 : kernANorm (posZ b) r (Wf (k - a) (j - i) (d - p + 1)) ≤ ENNReal.ofReal (B + R) :=
      (kernANorm_le_of_sub _ r _ _).trans ((add_le_add u2 w2.2).trans (ENNReal.ofReal_add hB0 hR0).symm.le)
    have e1 := bilin_le2 X (p := p) (p' := d - p) (d := d) (by omega) _ _ hR0 w1.2 hw2
    have e2 := bilin_le2 X (p := p) (p' := d - p) (d := d) (by omega) _ _ hB0 u1 w2.2
    refine (Lib.Taylor.kernANorm_add_le _ r _ _).trans ((add_le_add e1 e2).trans ?_)
    rw [← ENNReal.ofReal_add (by have := X.hm0; positivity) (by have := X.hm0; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp : ((p : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 3 := by exact_mod_cast (by omega : (p : ℕ) + 1 ≤ n + 3)
    have hp' : ((d - p : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 3 := by exact_mod_cast (by omega : d - (p : ℕ) + 1 ≤ n + 3)
    have hm := X.hm0
    have hc : (((p : ℕ) : ℝ) + 1) * (((d - p : ℕ) : ℝ) + 1) ≤ ((n : ℝ) + 3) ^ 2 := by
      rw [sq]; exact mul_le_mul hp hp' (by positivity) (by positivity)
    have hX : 0 ≤ m * (R * (2 * B + R)) := by positivity
    calc (((p : ℕ) : ℝ) + 1) * (((d - p : ℕ) : ℝ) + 1) * (m * (R * (B + R))) +
          (((p : ℕ) : ℝ) + 1) * (((d - p : ℕ) : ℝ) + 1) * (m * (B * R))
        = (((p : ℕ) : ℝ) + 1) * (((d - p : ℕ) : ℝ) + 1) * (m * (R * (2 * B + R))) := by ring
      _ ≤ ((n : ℝ) + 3) ^ 2 * (m * (R * (2 * B + R))) := mul_le_mul_of_nonneg_right hc hX
      _ = _ := by ring
  · simp only [quadTermZ, dif_neg hi, sub_self]
    rw [show (fun _ : Fin d → MSlot (FineZ b) (Link ℤ) N => (0 : ℝ)) = 0 from rfl, Lib.Resolvent.kernANorm_zero]
    exact zero_le

/-- **The error of one step**: `‖wNew - U_{j,k+1,d}‖_r`. -/
theorem step_err (X : Ctx N b Lc Lf c₀ C₀ r g gE m Γ J ΓT JT) {Y : ℕ → (d : ℕ) → MKern (FineZ b) (Link ℤ) N d}
    {n j k d : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) (hd : 1 ≤ d) (hdn : d ≤ n + 2)
    (Wf : ℕ → ℕ → (d : ℕ) → MKern (FineZ b) (Link ℤ) N d) {R B E : ℝ} (hR0 : 0 ≤ R) (hB0 : 0 ≤ B) (hE0 : 0 ≤ E)
    (hW : ∀ a ≤ k, ∀ i, 1 ≤ i → i ≤ n → ∀ d', 1 ≤ d' → kernANorm (posZ b) r (Wf a i d') ≠ ⊤ ∧
      kernANorm (posZ b) r (fun u => Wf a i d' u - heatU (gamF b Γ) Y i a d' u) ≤ ENNReal.ofReal R)
    (hU : ∀ a ≤ k, ∀ i, 1 ≤ i → i ≤ n → ∀ d', kernANorm (posZ b) r (heatU (gamF b Γ) Y i a d') ≤ ENNReal.ofReal B)
    (hE : kernANorm (posZ b) r (MKern.trace (perErr b Lf Γ) (heatU (gamF b Γ) Y j k (d + 2))) ≤ ENNReal.ofReal E) :
    kernANorm (posZ b) r (fun u => wNew b Lf Γ Wf j k d u - heatU (gamF b Γ) Y j (k + 1) d u) ≤
      ENNReal.ofReal (((n : ℝ) + 4) ^ 2 * (g * R + gE * R + E) +
        (n : ℝ) * ((k : ℝ) + 1) * ((n : ℝ) + 3) * (((n : ℝ) + 3) ^ 2 * m * (R * (2 * B + R)))) := by
  set U := heatU (gamF b Γ) Y
  have w0 := hW k le_rfl j hj hjn (d + 2) (by omega)
  have u0 := hU k le_rfl j hj hjn (d + 2)
  have hA := err_lap X hd w0.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top u0) hR0 hE0 w0.2 hE
  have hQ := Lib.Resolvent.kernANorm_triple_le (posZ b) r hjn hdn _ (by have := X.hm0; positivity)
    (quadTerm_err X hjn hd hdn Wf hR0 hB0 hW hU)
  have e : (fun u => wNew b Lf Γ Wf j k d u - U j (k + 1) d u) = fun u => ((k : ℝ) + 1)⁻¹ *
      ((MKern.lap (gamF b Γ) (Wf k j (d + 2)) u + MKern.lap (perErr b Lf Γ) (Wf k j (d + 2)) u -
        MKern.lap (gamF b Γ) (U j k (d + 2)) u) - 2⁻¹ * ∑ i : Fin j, ∑ a : Fin (k + 1), ∑ p : Fin (d + 1),
          (quadTermZ b Γ Wf j k d i a p u - quadTermZ b Γ (fun a i => U i a) j k d i a p u)) := by
    funext u
    have h1 := congrFun (heatQuad_eqZ (Γ := Γ) Wf j k d) u
    have h2 := congrFun (heatQuad_eqZ (Γ := Γ) (fun a i => U i a) j k d) u
    simp only [wNew, U, Lib.Resolvent.heatU_succ, if_neg (by omega : d ≠ 0)]
    simp only [U] at h2
    rw [h1, h2]
    simp only [Finset.sum_sub_distrib]
    ring
  rw [e]
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  refine (Lib.Resolvent.kernANorm_smul_le _ r _ _).trans ((mul_le_mul' (Lib.Resolvent.enorm_inv_le_one hk)
    ((Lib.Resolvent.kernANorm_sub_le _ r _ _).trans (add_le_add le_rfl ((Lib.Resolvent.kernANorm_smul_le _ r _ _).trans
      (mul_le_mul' (Lib.Resolvent.enorm_inv_le_one (by norm_num : (1 : ℝ) ≤ 2)) hQ))))).trans ?_)
  rw [one_mul, one_mul]
  refine (add_le_add hA le_rfl).trans ?_
  have hg := X.hg0
  have hgE := X.hgE0
  have hm := X.hm0
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (add_le_add ?_ le_rfl)
  have hd' : (d : ℝ) ≤ n + 2 := by exact_mod_cast hdn
  have hcoef : ((d : ℝ) + 2) * ((d : ℝ) + 1) / 2 ≤ ((n : ℝ) + 4) ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right hcoef (by positivity)

/-- The bound of the errors. -/
def eB (n : ℕ) (g gE m : ℝ) (Bk Ek : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => eB n g gE m Bk Ek k + (((n : ℝ) + 4) ^ 2 * ((g + gE) * eB n g gE m Bk Ek k + Ek k) +
      (n : ℝ) * ((k : ℝ) + 1) * ((n : ℝ) + 3) *
        (((n : ℝ) + 3) ^ 2 * m * (eB n g gE m Bk Ek k * (2 * Bk k + eB n g gE m Bk Ek k))))

theorem eB_nonneg {n : ℕ} {g gE m : ℝ} {Bk Ek : ℕ → ℝ} (hg : 0 ≤ g) (hgE : 0 ≤ gE) (hm : 0 ≤ m)
    (hB : ∀ k, 0 ≤ Bk k) (hE : ∀ k, 0 ≤ Ek k) : ∀ k, 0 ≤ eB n g gE m Bk Ek k
  | 0 => le_rfl
  | k + 1 => by
    have := eB_nonneg (n := n) hg hgE hm hB hE k
    have := hB k
    have := hE k
    simp only [eB]
    positivity

theorem eB_mono {n : ℕ} {g gE m : ℝ} {Bk Ek : ℕ → ℝ} (hg : 0 ≤ g) (hgE : 0 ≤ gE) (hm : 0 ≤ m)
    (hB : ∀ k, 0 ≤ Bk k) (hE : ∀ k, 0 ≤ Ek k) {a k : ℕ} (h : a ≤ k) :
    eB n g gE m Bk Ek a ≤ eB n g gE m Bk Ek k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine ih.trans ?_
    have := eB_nonneg (n := n) hg hgE hm hB hE k
    have := hB k
    have := hE k
    simp only [eB]
    have : 0 ≤ ((n : ℝ) + 4) ^ 2 * ((g + gE) * eB n g gE m Bk Ek k + Ek k) +
        (n : ℝ) * ((k : ℝ) + 1) * ((n : ℝ) + 3) *
          (((n : ℝ) + 3) ^ 2 * m * (eB n g gE m Bk Ek k * (2 * Bk k + eB n g gE m Bk Ek k))) := by positivity
    linarith

theorem err_final {n k : ℕ} {g gE m e B Ek ε : ℝ} (hm : 0 ≤ m) (he : 0 ≤ e) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ((n : ℝ) + 4) ^ 2 * (g * (e * ε) + gE * (e * ε) + Ek * ε) +
        (n : ℝ) * ((k : ℝ) + 1) * ((n : ℝ) + 3) * (((n : ℝ) + 3) ^ 2 * m * ((e * ε) * (2 * B + e * ε))) ≤
      (e + (((n : ℝ) + 4) ^ 2 * ((g + gE) * e + Ek) +
        (n : ℝ) * ((k : ℝ) + 1) * ((n : ℝ) + 3) * (((n : ℝ) + 3) ^ 2 * m * (e * (2 * B + e))))) * ε := by
  have h1 : (e * ε) * (2 * B + e * ε) ≤ ε * (e * (2 * B + e)) := by
    have : e * ε * (e * ε) ≤ ε * (e * e) := by
      have h3 : e * e * (ε * ε) ≤ e * e * ε := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      nlinarith
    nlinarith
  have hQ : 0 ≤ (n : ℝ) * ((k : ℝ) + 1) * ((n : ℝ) + 3) * (((n : ℝ) + 3) ^ 2 * m) := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hQ
  have h4 := mul_nonneg he hε0
  nlinarith

/-- **The periodisation of the torus recursion**, with the error bound `e_k ε`. -/
theorem per_induct (X : Ctx N b Lc Lf c₀ C₀ r g gE m Γ J ΓT JT) (n : ℕ)
    {Y : ℕ → (d : ℕ) → MKern (FineZ b) (Link ℤ) N d} {YT : ℕ → (d : ℕ) → MKern (FreeT b Lf) (Link (Torus Lc)) N d}
    (hY : HeatSeedDeg Y) (hYT : HeatSeedDeg YT)
    (hseed : ∀ j, 1 ≤ j → j ≤ n → ∀ d, 1 ≤ d → Good b Lc Lf r (Y j d) ∧ YT j d = perMK b Lc Lf (Y j d))
    {Bk Ek : ℕ → ℝ} (hB0 : ∀ k, 0 ≤ Bk k) (hE0 : ∀ k, 0 ≤ Ek k) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hU : ∀ k, ∀ a ≤ k, ∀ j, 1 ≤ j → j ≤ n → ∀ d,
      kernANorm (posZ b) r (heatU (gamF b Γ) Y j a d) ≤ ENNReal.ofReal (Bk k))
    (hE : ∀ k j, 1 ≤ j → j ≤ n → ∀ d,
      kernANorm (posZ b) r (MKern.trace (perErr b Lf Γ) (heatU (gamF b Γ) Y j k (d + 2))) ≤
        ENNReal.ofReal (Ek k * ε)) :
    ∀ k, ∀ a ≤ k, ∀ j, 1 ≤ j → j ≤ n → ∀ d, 1 ≤ d → ∃ W, Good b Lc Lf r W ∧
      kernANorm (posZ b) r (fun u => W u - heatU (gamF b Γ) Y j a d u) ≤
        ENNReal.ofReal (eB n g gE m Bk Ek k * ε) ∧
      heatU (gamT b ΓT) YT j a d = perMK b Lc Lf W := by
  have hops := X.hO.2.2.2.2.2.2.1 b Lc Lf c₀ C₀ r Γ J ΓT JT X.per X.hr
  have hsub0 : ∀ {d : ℕ} (F : MKern (FineZ b) (Link ℤ) N d), kernANorm (posZ b) r (fun u => F u - F u) = 0 := by
    intro d F
    simp only [sub_self]
    exact Lib.Resolvent.kernANorm_zero _ r
  intro k
  induction k with
  | zero =>
    intro a ha j hj hjn d hd
    obtain rfl : a = 0 := by omega
    have hs := hseed j hj hjn d hd
    have eZ : heatU (gamF b Γ) Y j 0 d = (Y j d).sym := by rw [Lib.Resolvent.heatU_zero, if_neg (by omega)]
    have eT : heatU (gamT b ΓT) YT j 0 d = (YT j d).sym := by rw [Lib.Resolvent.heatU_zero, if_neg (by omega)]
    refine ⟨(Y j d).sym, ⟨perInv_sym X.hL hs.1.1, ne_top_of_le_ne_top hs.1.2 (X.hO.2.2.2.1 _ _ _ (posZ b) r d _)⟩,
      ?_, ?_⟩
    · rw [eZ, hsub0]; exact zero_le
    · rw [eT, hs.2, (hops.1 d _ hs.1.1 hs.1.2).1]
  | succ k ih =>
    intro a ha j hj hjn d hd
    rcases Nat.lt_or_ge a (k + 1) with hak | hak
    · obtain ⟨W, hW1, hW2, hW3⟩ := ih a (by omega) j hj hjn d hd
      refine ⟨W, hW1, hW2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (eB_mono X.hg0 X.hgE0 X.hm0 hB0 hE0 (Nat.le_succ k)) hε0)), hW3⟩
    obtain rfl : a = k + 1 := by omega
    by_cases hdj : j + 2 < d
    · refine ⟨0, good_zero X.hL, ?_, ?_⟩
      · rw [Lib.Resolvent.heatU_eq_zero_of X.hO _ hY hj hdj]
        have := hsub0 (0 : MKern (FineZ b) (Link ℤ) N d)
        rw [this]; exact zero_le
      · rw [Lib.Resolvent.heatU_eq_zero_of X.hO _ hYT hj hdj, perMK_zero]
    choose Wc hWc using ih
    let Wf : ℕ → ℕ → (d : ℕ) → MKern (FineZ b) (Link ℤ) N d := fun a i d' =>
      if h : a ≤ k ∧ 1 ≤ i ∧ i ≤ n ∧ 1 ≤ d' then Wc a h.1 i h.2.1 h.2.2.1 d' h.2.2.2 else 0
    have hWf : ∀ a ≤ k, ∀ i, 1 ≤ i → i ≤ n → ∀ d', 1 ≤ d' → Good b Lc Lf r (Wf a i d') ∧
        kernANorm (posZ b) r (fun u => Wf a i d' u - heatU (gamF b Γ) Y i a d' u) ≤
          ENNReal.ofReal (eB n g gE m Bk Ek k * ε) ∧
        heatU (gamT b ΓT) YT i a d' = perMK b Lc Lf (Wf a i d') := by
      intro a ha i hi hin d' hd'
      have : Wf a i d' = Wc a ha i hi hin d' hd' := dif_pos ⟨ha, hi, hin, hd'⟩
      rw [this]
      exact hWc a ha i hi hin d' hd'
    have w0 := hWf k le_rfl j hj hjn (d + 2) (by omega)
    obtain ⟨hgood, heq⟩ := step_ident X (YT := YT) Wf hd ⟨w0.1, w0.2.2⟩
      (fun a ha i hi hij d' hd' => ⟨(hWf a ha i hi (by omega) d' hd').1, (hWf a ha i hi (by omega) d' hd').2.2⟩)
    have he := eB_nonneg (n := n) X.hg0 X.hgE0 X.hm0 hB0 hE0 k
    have hR0 : 0 ≤ eB n g gE m Bk Ek k * ε := mul_nonneg he hε0
    have herr := step_err X (Y := Y) hj hjn hd (by omega) Wf hR0 (hB0 k) (mul_nonneg (hE0 k) hε0)
      (fun a ha i hi hin d' hd' => ⟨(hWf a ha i hi hin d' hd').1.2, (hWf a ha i hi hin d' hd').2.1⟩)
      (fun a ha i hi hin d' => hU k a ha i hi hin d') (hE k j hj hjn d)
    refine ⟨wNew b Lf Γ Wf j k d, hgood, herr.trans (ENNReal.ofReal_le_ofReal ?_), heq⟩
    simp only [eB]
    exact err_final X.hm0 he hε0 hε1

end YMFlow.M2.Proofs.GraphsTorus
