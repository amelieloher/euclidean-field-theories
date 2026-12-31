module

public import YMFlow.Lib.Resolvent.RX1
public import YMFlow.Lib.Resolvent.PK1
public import YMFlow.Lib.Resolvent.PK3
public import YMFlow.Lib.Ward.PK1
public import YMFlow.Lib.Series.PK1
public import YMFlow.Lib.Torus.Torus09
public import YMFlow.Lib.Misc.XQ1
public import YMFlow.Lib.Ward.XQ1

/-!
# x.joint, helper: kernels which decay exponentially in transport frames

The class `YMFlow.Lib.Resolvent.Gd` (covariant under the magnetic translations and `ad_X`, exponential decay in transport frames) between
the five spaces of labels is closed under products (`fc_mul`: the frame of a product is the product of the frames up
to the phase `exp(𝔷·area)`, and the area is at most `|x - y||y - z|`), sums and adjoints.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ}

section Decay

variable {S S' S'' : Type}

theorem mx_ite_le (p : Prop) [Decidable p] (M : LieEnd N) : YMFlow.Lib.Taylor.mx (if p then M else 0) ≤ YMFlow.Lib.Taylor.mx M := by
  split_ifs
  · exact le_rfl
  · rw [YMFlow.Lib.Taylor.mx_zero]; exact YMFlow.Lib.Taylor.mx_nonneg _

theorem expDecay_iff {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'} :
    F.ExpDecay X dS dS' ↔ ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (j : Fin 3) s s',
      YMFlow.Lib.Taylor.mx (YMFlow.Lib.Taylor.fc X dS dS' F j s s') ≤ C * Real.exp (-(c * enorm4 (dS.pos s - dS'.pos s'))) := by
  constructor
  · rintro ⟨C, c, hc, h⟩
    refine ⟨(Fintype.card (LieIdx N) : ℝ) ^ 2 * |C|, c, by positivity, hc, fun j s s' => ?_⟩
    rw [mul_assoc]
    refine Lib.Misc.mx_le_of_abs fun α β => (h j s s' α β).trans ?_
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _)
  · rintro ⟨C, c, -, hc, h⟩
    exact ⟨C, c, hc, fun j s s' α β => (YMFlow.Lib.Taylor.abs_le_mx _ α β).trans (h j s s')⟩

theorem abs_sig_le (x y z : Dir → ℝ) :
    |YMFlow.Lib.Resolvent.sig x y z| ≤ enorm4 (x - y) * enorm4 (y - z) := by
  rw [YMFlow.Lib.Resolvent.sig_eq]
  set u := x - y with hu
  set v := y - z with hv
  have e : x - z = u + v := by rw [hu, hv]; abel
  rw [e]
  have h1 : (1 / 2 : ℝ) * (u 0 * (u + v) 1 - (u + v) 0 * u 1) = (1 / 2) * (u 0 * v 1 - v 0 * u 1) := by
    simp only [Pi.add_apply]; ring
  rw [h1, abs_mul]
  have a0 := YMFlow.Lib.Misc.abs_le_enorm4 u 0
  have a1 := YMFlow.Lib.Misc.abs_le_enorm4 u 1
  have b0 := YMFlow.Lib.Misc.abs_le_enorm4 v 0
  have b1 := YMFlow.Lib.Misc.abs_le_enorm4 v 1
  have h2 : |u 0 * v 1 - v 0 * u 1| ≤ enorm4 u * enorm4 v + enorm4 v * enorm4 u := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hu0 := YMFlow.Lib.Misc.enorm4_nonneg u
    have hv0 := YMFlow.Lib.Misc.enorm4_nonneg v
    gcongr
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- One term of `fc_mul`. -/
def tmul (X : Lie N) (σ : ℝ) (f g : Fin 3 → LieEnd N) (j : Fin 3) : LieEnd N :=
  ∑ m : Fin 3, ∑ a : Fin 3, ∑ c : Fin 3,
    if (m : ℕ) + a + c = j then σ ^ (m : ℕ) • (YMFlow.Lib.Misc.Am X m * f a * g c) else 0

theorem mx_tmul_le (X : Lie N) (σ : ℝ) (f g : Fin 3 → LieEnd N) (j : Fin 3) {B B' : ℝ}
    (hf : ∀ a, YMFlow.Lib.Taylor.mx (f a) ≤ B) (hg : ∀ a, YMFlow.Lib.Taylor.mx (g a) ≤ B') :
    YMFlow.Lib.Taylor.mx (tmul X σ f g j) ≤ 9 * (∑ m : Fin 3, YMFlow.Lib.Taylor.mx (YMFlow.Lib.Misc.Am X m)) * (1 + |σ|) ^ 2 * B * B' := by
  have hB : 0 ≤ B := (YMFlow.Lib.Taylor.mx_nonneg _).trans (hf 0)
  have hσ : ∀ m : Fin 3, |σ| ^ (m : ℕ) ≤ (1 + |σ|) ^ 2 := fun m =>
    (pow_le_pow_left₀ (abs_nonneg σ) (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg σ]) (by omega))
  have ht : ∀ m a c : Fin 3, YMFlow.Lib.Taylor.mx (if (m : ℕ) + a + c = j then
      σ ^ (m : ℕ) • (YMFlow.Lib.Misc.Am X m * f a * g c) else 0) ≤
      YMFlow.Lib.Taylor.mx (YMFlow.Lib.Misc.Am X m) * ((1 + |σ|) ^ 2 * B * B') := fun m a c => by
    refine (mx_ite_le _ _).trans ?_
    rw [YMFlow.Lib.Taylor.mx_smul, abs_pow]
    calc |σ| ^ (m : ℕ) * YMFlow.Lib.Taylor.mx (YMFlow.Lib.Misc.Am X m * f a * g c)
        ≤ (1 + |σ|) ^ 2 * (YMFlow.Lib.Taylor.mx (YMFlow.Lib.Misc.Am X m) * B * B') := by
          refine mul_le_mul (hσ m) ((YMFlow.Lib.Resolvent.mx_mul3_le _ _ _).trans ?_) (YMFlow.Lib.Taylor.mx_nonneg _) (by positivity)
          have := YMFlow.Lib.Taylor.mx_nonneg (YMFlow.Lib.Misc.Am X m)
          have h1 := hf a
          have h2 := hg c
          have h3 := YMFlow.Lib.Taylor.mx_nonneg (g c)
          have h4 := YMFlow.Lib.Taylor.mx_nonneg (f a)
          gcongr
      _ = _ := by ring
  unfold tmul
  refine (YMFlow.Lib.Taylor.mx_sum_le _ _).trans ?_
  calc ∑ m : Fin 3, YMFlow.Lib.Taylor.mx (∑ a : Fin 3, ∑ c : Fin 3, if (m : ℕ) + a + c = j then
        σ ^ (m : ℕ) • (YMFlow.Lib.Misc.Am X m * f a * g c) else 0)
      ≤ ∑ m : Fin 3, ∑ _a : Fin 3, ∑ _c : Fin 3, YMFlow.Lib.Taylor.mx (YMFlow.Lib.Misc.Am X m) * ((1 + |σ|) ^ 2 * B * B') := by
        refine Finset.sum_le_sum fun m _ => (YMFlow.Lib.Taylor.mx_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
          (YMFlow.Lib.Taylor.mx_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ht m a c))
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        push_cast
        ring

theorem exp_absorb2 {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 ≤ r →
    (1 + r) ^ 2 * Real.exp (-(c * r)) ≤ K * Real.exp (-(c / 2 * r)) := by
  obtain ⟨K, hK, h⟩ := YMFlow.Lib.Series.exp_absorb hc 2
  refine ⟨K, hK, fun r hr => ?_⟩
  have := h r hr
  rwa [show ((1 + r) ^ (2 : ℝ) : ℝ) = (1 + r) ^ 2 from by norm_cast] at this

theorem mx_tsum_le {ι : Type} {f : ι → LieEnd N} {g : ι → ℝ} (hg : Summable g) (h : ∀ i, YMFlow.Lib.Taylor.mx (f i) ≤ g i) :
    YMFlow.Lib.Taylor.mx (∑' i, f i) ≤ (Fintype.card (LieIdx N) : ℝ) ^ 2 * ∑' i, g i := by
  have hf := YMFlow.Lib.Resolvent.summable_of_mx hg h
  refine Lib.Misc.mx_le_of_abs fun α β => ?_
  rw [YMFlow.Lib.Misc.mat_tsum_apply_real hf]
  have h1 : ∀ i, ‖f i α β‖ ≤ g i := fun i => (YMFlow.Lib.Taylor.abs_le_mx _ α β).trans (h i)
  exact tsum_of_norm_bounded hg.hasSum h1

/-- **Exponential decay in transport frames is closed under products.** -/
theorem expDecay_mul {X : Lie N} {b : ℕ} (hb : 1 ≤ b) {κ κ₀ κ' : JSpace} {J : TKer N κ.Ty κ₀.Ty}
    {F : TKer N κ₀.Ty κ'.Ty} (hJC : J.CommColourX X) (hs : J.MulSummable F)
    (hJ : J.ExpDecay X (κ.sites b) (κ₀.sites b)) (hF : F.ExpDecay X (κ₀.sites b) (κ'.sites b)) :
    (J.mul F).ExpDecay X (κ.sites b) (κ'.sites b) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h₁⟩ := expDecay_iff.1 hJ
  obtain ⟨C₂, c₂, hC₂, hc₂, h₂⟩ := expDecay_iff.1 hF
  obtain ⟨K₁, hK₁, hk₁⟩ := exp_absorb2 hc₁
  obtain ⟨K₂, hK₂, hk₂⟩ := exp_absorb2 hc₂
  set c := min c₁ c₂ with hc
  have hc0 : 0 < c := lt_min hc₁ hc₂
  obtain ⟨Z, hZ⟩ := YMFlow.Lib.Series.count_space κ₀ hb (c := c / 4) (by linarith)
  set A := ∑ m : Fin 3, YMFlow.Lib.Taylor.mx (YMFlow.Lib.Misc.Am X m) with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => YMFlow.Lib.Taylor.mx_nonneg _
  set B := 9 * A * (C₁ * K₁) * (C₂ * K₂) with hB
  have hB0 : 0 ≤ B := by positivity
  refine expDecay_iff.2 ⟨(Fintype.card (LieIdx N) : ℝ) ^ 2 * (B * |Z|), c / 4, by positivity, by linarith,
    fun j s s'' => ?_⟩
  rw [YMFlow.Lib.Resolvent.fc_mul (dS₀ := κ₀.sites b) hJC hs j s s'']
  set x := (κ.sites b).pos s
  set z := (κ'.sites b).pos s''
  have hterm : ∀ s' : κ₀.Ty, YMFlow.Lib.Taylor.mx (tmul X (YMFlow.Lib.Resolvent.sig x ((κ₀.sites b).pos s') z)
      (fun a => YMFlow.Lib.Taylor.fc X (κ.sites b) (κ₀.sites b) J a s s')
      (fun a => YMFlow.Lib.Taylor.fc X (κ₀.sites b) (κ'.sites b) F a s' s'') j) ≤
      B * Real.exp (-(c / 4 * enorm4 (x - z))) * Real.exp (-(c / 4 * ‖z - (κ₀.sites b).pos s'‖)) := by
    intro s'
    set y := (κ₀.sites b).pos s'
    refine (mx_tmul_le X _ _ _ j (fun a => h₁ a s s') (fun a => h₂ a s' s'')).trans ?_
    have hu := YMFlow.Lib.Misc.enorm4_nonneg (x - y)
    have hv := YMFlow.Lib.Misc.enorm4_nonneg (y - z)
    have k1 := hk₁ _ hu
    have k2 := hk₂ _ hv
    have hσ : (1 + |YMFlow.Lib.Resolvent.sig x y z|) ^ 2 ≤ (1 + enorm4 (x - y)) ^ 2 * (1 + enorm4 (y - z)) ^ 2 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have := abs_sig_le x y z
      nlinarith
    have hexp : Real.exp (-(c₁ / 2 * enorm4 (x - y))) * Real.exp (-(c₂ / 2 * enorm4 (y - z))) ≤
        Real.exp (-(c / 4 * enorm4 (x - z))) * Real.exp (-(c / 4 * ‖z - y‖)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have t1 : enorm4 (x - z) ≤ enorm4 (x - y) + enorm4 (y - z) := by
        have := YMFlow.Lib.Taylor.enorm4_add_le (x - y) (y - z)
        rwa [sub_add_sub_cancel] at this
      have t2 : ‖z - y‖ ≤ enorm4 (y - z) := by rw [norm_sub_rev]; exact Lib.Poly.norm_le_enorm4 _
      have m1 : c * enorm4 (x - y) ≤ c₁ * enorm4 (x - y) := mul_le_mul_of_nonneg_right (min_le_left _ _) hu
      have m2 : c * enorm4 (y - z) ≤ c₂ * enorm4 (y - z) := mul_le_mul_of_nonneg_right (min_le_right _ _) hv
      nlinarith
    calc 9 * A * (1 + |YMFlow.Lib.Resolvent.sig x y z|) ^ 2 * (C₁ * Real.exp (-(c₁ * enorm4 (x - y)))) *
          (C₂ * Real.exp (-(c₂ * enorm4 (y - z))))
        ≤ 9 * A * ((1 + enorm4 (x - y)) ^ 2 * (1 + enorm4 (y - z)) ^ 2) *
          (C₁ * Real.exp (-(c₁ * enorm4 (x - y)))) * (C₂ * Real.exp (-(c₂ * enorm4 (y - z)))) := by gcongr
      _ = 9 * A * C₁ * C₂ * (((1 + enorm4 (x - y)) ^ 2 * Real.exp (-(c₁ * enorm4 (x - y)))) *
          ((1 + enorm4 (y - z)) ^ 2 * Real.exp (-(c₂ * enorm4 (y - z))))) := by ring
      _ ≤ 9 * A * C₁ * C₂ * ((K₁ * Real.exp (-(c₁ / 2 * enorm4 (x - y)))) *
          (K₂ * Real.exp (-(c₂ / 2 * enorm4 (y - z))))) := by gcongr
      _ = B * (Real.exp (-(c₁ / 2 * enorm4 (x - y))) * Real.exp (-(c₂ / 2 * enorm4 (y - z)))) := by
          rw [hB]; ring
      _ ≤ B * (Real.exp (-(c / 4 * enorm4 (x - z))) * Real.exp (-(c / 4 * ‖z - y‖))) := by gcongr
      _ = _ := by ring
  refine (mx_tsum_le ((hZ z).1.mul_left _) hterm).trans ?_
  rw [tsum_mul_left]
  have h3 := (hZ z).2.trans (le_abs_self Z)
  calc _ ≤ (Fintype.card (LieIdx N) : ℝ) ^ 2 * (B * Real.exp (-(c / 4 * enorm4 (x - z))) * |Z|) := by gcongr
    _ = _ := by ring

theorem expDecay_add {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {F G : TKer N S S'}
    (hF : F.ExpDecay X dS dS') (hG : G.ExpDecay X dS dS') : (F + G).ExpDecay X dS dS' := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h₁⟩ := expDecay_iff.1 hF
  obtain ⟨C₂, c₂, hC₂, hc₂, h₂⟩ := expDecay_iff.1 hG
  refine expDecay_iff.2 ⟨C₁ + C₂, min c₁ c₂, by positivity, lt_min hc₁ hc₂, fun j s s' => ?_⟩
  have e : YMFlow.Lib.Taylor.fc X dS dS' (F + G) j s s' =
      YMFlow.Lib.Taylor.fc X dS dS' F j s s' + YMFlow.Lib.Taylor.fc X dS dS' G j s s' := by
    ext α β
    exact YMFlow.Lib.Resolvent.taylorCoeff_frame_add X dS dS' F G j s s' α β
  rw [e, add_mul]
  have hu := YMFlow.Lib.Misc.enorm4_nonneg (dS.pos s - dS'.pos s')
  refine (YMFlow.Lib.Taylor.mx_add_le _ _).trans (add_le_add ((h₁ j s s').trans ?_) ((h₂ j s s').trans ?_))
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hu))) hC₁
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hu))) hC₂

theorem expDecay_neg {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'}
    (hF : F.ExpDecay X dS dS') : (-F).ExpDecay X dS dS' := by
  obtain ⟨C, c, hc, h⟩ := hF
  refine ⟨C, c, hc, fun j s s' α β => ?_⟩
  have e : taylorCoeff j (fun t => (-F).frame X dS dS' t s s' α β) =
      -taylorCoeff j (fun t => F.frame X dS dS' t s s' α β) := by
    rw [← neg_one_mul (taylorCoeff _ _), ← YMFlow.Lib.Taylor.taylorCoeff_const_mul]
    congr 1
    funext t
    rw [YMFlow.Lib.Ward.frame_neg]
    simp
  rw [e, abs_neg]
  exact h j s s' α β

theorem expDecay_adj {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'} (hC : F.CommColourX X)
    (hF : F.ExpDecay X dS dS') : F.adj.ExpDecay X dS' dS := by
  obtain ⟨C, c, hc, h⟩ := hF
  refine ⟨C, c, hc, fun j s' s α β => ?_⟩
  rw [YMFlow.Lib.Resolvent.taylorCoeff_frame_adj dS dS' hC j s s' α β]
  have e : enorm4 (dS'.pos s' - dS.pos s) = enorm4 (dS.pos s - dS'.pos s') := by
    rw [← YMFlow.Lib.Taylor.enorm4_neg, neg_sub]
  rw [e]
  exact h j s s' β α

end Decay

/-! ## The class -/

variable {X : Lie N} {b : ℕ} {κ κ₀ κ' κ'' : JSpace}

theorem Gd.loc {F : TKer N κ.Ty κ'.Ty} (h : YMFlow.Lib.Resolvent.Gd X b κ κ' F) : LL (wS (κ.sites b)) (wS (κ'.sites b)) (tl F.lab) :=
  YMFlow.Lib.Resolvent.ll_of_exp h.dec

theorem Gd.nn (hb : 1 ≤ b) {F : TKer N κ.Ty κ₀.Ty} {G : TKer N κ₀.Ty κ'.Ty} (hF : YMFlow.Lib.Resolvent.Gd X b κ κ₀ F)
    (hG : YMFlow.Lib.Resolvent.Gd X b κ₀ κ' G) : NN F G := fun p q =>
  nn_vd_vg (isWt_sites hb κ₀) ((Gd.loc (h := hF)).row (isWt_sites hb κ) p) (((Gd.loc (h := hG)).col (isWt_sites hb κ') q).vg)

theorem Gd.mul (hb : 1 ≤ b) {F : TKer N κ.Ty κ₀.Ty} {G : TKer N κ₀.Ty κ'.Ty} (hF : YMFlow.Lib.Resolvent.Gd X b κ κ₀ F)
    (hG : YMFlow.Lib.Resolvent.Gd X b κ₀ κ' G) : YMFlow.Lib.Resolvent.Gd X b κ κ' (F.mul G) :=
  have hs := ((Gd.nn (hF := hF)) hb hG).mulSummable
  have h := YMFlow.Lib.Resolvent.comm_mul hb hF.mag hF.col hG.mag hG.col hs
  ⟨h.1, h.2, expDecay_mul hb hF.col hs hF.dec hG.dec⟩

theorem Gd.add {F G : TKer N κ.Ty κ'.Ty} (hF : YMFlow.Lib.Resolvent.Gd X b κ κ' F) (hG : YMFlow.Lib.Resolvent.Gd X b κ κ' G) : YMFlow.Lib.Resolvent.Gd X b κ κ' (F + G) :=
  ⟨YMFlow.Lib.Resolvent.commMagnetic_add hF.mag hG.mag, YMFlow.Lib.Resolvent.commColourX_add hF.col hG.col,
    expDecay_add hF.dec hG.dec⟩

theorem Gd.sub {F G : TKer N κ.Ty κ'.Ty} (hF : YMFlow.Lib.Resolvent.Gd X b κ κ' F) (hG : YMFlow.Lib.Resolvent.Gd X b κ κ' G) : YMFlow.Lib.Resolvent.Gd X b κ κ' (F - G) :=
  ⟨YMFlow.Lib.Torus.commMagnetic_sub hF.mag hG.mag, YMFlow.Lib.Misc.commColourX_sub hF.col hG.col,
    by rw [sub_eq_add_neg]; exact expDecay_add hF.dec (expDecay_neg hG.dec)⟩

theorem Gd.adj (hb : 1 ≤ b) {F : TKer N κ.Ty κ'.Ty} (hF : YMFlow.Lib.Resolvent.Gd X b κ κ' F) : YMFlow.Lib.Resolvent.Gd X b κ' κ F.adj :=
  ⟨YMFlow.Lib.Resolvent.commMagnetic_adj (YMFlow.Lib.Resolvent.pos_shift κ hb) (YMFlow.Lib.Resolvent.pos_shift κ' hb)
    hF.mag hF.col, YMFlow.Lib.Resolvent.commColourX_adj hF.col, expDecay_adj hF.col hF.dec⟩

theorem Gd.assoc (hb : 1 ≤ b) {F : TKer N κ.Ty κ₀.Ty} {G : TKer N κ₀.Ty κ'.Ty} {H : TKer N κ'.Ty κ''.Ty}
    (hF : YMFlow.Lib.Resolvent.Gd X b κ κ₀ F) (hG : YMFlow.Lib.Resolvent.Gd X b κ₀ κ' G) (hH : YMFlow.Lib.Resolvent.Gd X b κ' κ'' H) : (F.mul G).mul H = F.mul (G.mul H) :=
  YMFlow.Lib.Resolvent.assoc_of ((Gd.nn (hF := hF)) hb hG) ((Gd.nn (hF := hG)) hb hH) ((Gd.nn (hF := ((Gd.mul (hF := hF)) hb hG))) hb hH) ((Gd.nn (hF := hF)) hb ((Gd.mul (hF := hG)) hb hH)) fun p q =>
    trip_dlg (isWt_sites hb κ₀) (isWt_sites hb κ') ((Gd.loc (h := hF)).row (isWt_sites hb κ) p) (Gd.loc (h := hG)).1
      ((Gd.loc (h := hH)).col (isWt_sites hb κ'') q).vg

end YMFlow.M3.Proofs.Joint
