module

public import SigmaModel.Proofs.Moves.ReflectedBoundary.SiteIncrement
public import SigmaModel.Proofs.Compact.LocalCentres.MatchConstruction

/-!
# Symmetric one-site increment density (P2:L1226–1239)

The density is obtained by telescoping in both coordinate orders. At constant
fields the two densities cancel by a spin isometry.
-/

public section

namespace SigmaModel.CompactBoundary

open Compact CompactLocalCentres

noncomputable section

variable {R n : ℕ} [NeZero R]

/-- Site labels in lexicographic representative order. -/
def siteLabel : Site R R ≃ Fin (R * R) :=
  ((ZMod.finEquiv R).symm.toEquiv.prodCongr (ZMod.finEquiv R).symm.toEquiv).trans
    finProdFinEquiv

theorem siteLabel_val (x : Site R R) :
    (siteLabel x).val = x.1.val * R + x.2.val := by
  cases R with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ R =>
    change x.2.val + (R + 1) * x.1.val = x.1.val * (R + 1) + x.2.val
    rw [Nat.mul_comm, Nat.add_comm]

/-- A simultaneous short displacement, whose arbitrary partial updates stay in the chart. -/
structure ShortStep (τ : ℝ) (R n : ℕ) [NeZero R] where
  old : Config (Site R R) n
  new : Config (Site R R) n
  old_chart : ∀ e, chord old e ≤ τ / 8
  new_chart : ∀ e, chord new e ≤ τ / 8
  close : ∀ x, ‖(new x : Amb n) - old x‖ ≤ τ / 8

def ShortStep.reverse {τ : ℝ} (P : ShortStep τ R n) : ShortStep τ R n where
  old := P.new
  new := P.old
  old_chart := P.new_chart
  new_chart := P.old_chart
  close x := by rw [norm_sub_rev]; exact P.close x

def mix {τ : ℝ} (P : ShortStep τ R n) (i : ℕ) : Config (Site R R) n :=
  fun x => if (siteLabel x).val < i then P.new x else P.old x

theorem mix_chart {τ : ℝ} (hτ : 0 < τ) (P : ShortStep τ R n) (i : ℕ) :
    mix P i ∈ chart (τ / 2) := by
  have hclose (x : Site R R) : ‖(mix P i x : Amb n) - P.old x‖ ≤ τ / 8 := by
    unfold mix
    split
    · exact P.close x
    · simp; positivity
  intro e
  change ‖(mix P i e.1 : Amb n) - mix P i e.tip‖ < τ / 2
  have h := P.old_chart e
  change ‖(P.old e.1 : Amb n) - P.old e.tip‖ ≤ τ / 8 at h
  calc
    _ ≤ ‖(mix P i e.1 : Amb n) - P.old e.1‖ +
        (‖(P.old e.1 : Amb n) - P.old e.tip‖ +
          ‖(P.old e.tip : Amb n) - mix P i e.tip‖) :=
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    _ < _ := by rw [norm_sub_rev (P.old e.tip : Amb n)]; linarith [hclose e.1, hclose e.tip]

theorem mix_next {τ : ℝ} (P : ShortStep τ R n) (x : Site R R) :
    mix P ((siteLabel x).val + 1) =
      Function.update (mix P (siteLabel x).val) x (P.new x) := by
  funext y
  by_cases hy : y = x
  · subst y; simp [mix]
  · have hne : (siteLabel y).val ≠ (siteLabel x).val :=
      fun h => hy (siteLabel.injective (Fin.ext h))
    simp only [Function.update_of_ne hy, mix]
    simp only [show ((siteLabel y).val < (siteLabel x).val + 1) ↔
      (siteLabel y).val < (siteLabel x).val by omega]

def forwardDensity {τ : ℝ} (G : Config (Site R R) n → ℝ)
    (P : ShortStep τ R n) (x : Site R R) : ℝ :=
  G (mix P ((siteLabel x).val + 1)) - G (mix P (siteLabel x).val)

def density {τ : ℝ} (G : Config (Site R R) n → ℝ)
    (P : ShortStep τ R n) (x : Site R R) : ℝ :=
  (forwardDensity G P x - forwardDensity G P.reverse x) / 2

theorem forward_sum {τ : ℝ} (G : Config (Site R R) n → ℝ) (P : ShortStep τ R n) :
    ∑ x, forwardDensity G P x = G P.new - G P.old := by
  unfold forwardDensity
  rw [← Equiv.sum_comp (siteLabel.symm) (fun x =>
    G (mix P ((siteLabel x).val + 1)) - G (mix P (siteLabel x).val))]
  simp only [Equiv.apply_symm_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => G (mix P (i + 1)) - G (mix P i)),
    Finset.sum_range_sub (fun i => G (mix P i))]
  congr 1
  congr 1
  funext x
  simp [mix, (siteLabel x).isLt]

theorem density_sum {τ : ℝ} (G : Config (Site R R) n → ℝ) (P : ShortStep τ R n) :
    ∑ x, density G P x = G P.new - G P.old := by
  simp only [density, ← Finset.sum_div, Finset.sum_sub_distrib, forward_sum,
    ShortStep.reverse]
  ring

theorem forward_bound {τ C c : ℝ} (G : Config (Site R R) n → ℝ)
    (hG : IsRegularEnergy τ C c G) (hτ : 0 < τ) (hτ1 : τ < 1) (hC : 0 ≤ C)
    (P : ShortStep τ R n) (x : Site R R) : |forwardDensity G P x| ≤ C := by
  unfold forwardDensity
  rw [mix_next]
  apply small_site_increment hG hτ hτ1 hC _ (mix_chart hτ P _) x
  simpa [mix] using P.close x

theorem density_bound {τ C c : ℝ} (G : Config (Site R R) n → ℝ)
    (hG : IsRegularEnergy τ C c G) (hτ : 0 < τ) (hτ1 : τ < 1) (hC : 0 ≤ C)
    (P : ShortStep τ R n) (x : Site R R) : |density G P x| ≤ C := by
  have h₁ := abs_le.mp (forward_bound G hG hτ hτ1 hC P x)
  have h₂ := abs_le.mp (forward_bound G hG hτ hτ1 hC P.reverse x)
  exact abs_le.mpr ⟨by unfold density; linarith, by unfold density; linarith⟩
 

private theorem label_lt_iff (x y : Site R R) :
    (siteLabel x).val < (siteLabel y).val ↔
      x.1.val < y.1.val ∨ (x.1.val = y.1.val ∧ x.2.val < y.2.val) := by
  rw [siteLabel_val, siteLabel_val]
  have hx := ZMod.val_lt x.2
  have hy := ZMod.val_lt y.2
  rcases lt_trichotomy x.1.val y.1.val with h | h | h
  · have hm := Nat.mul_le_mul_right R (show x.1.val + 1 ≤ y.1.val by omega)
    rw [Nat.add_mul, one_mul] at hm
    omega
  · rw [h]; omega
  · have hm := Nat.mul_le_mul_right R (show y.1.val + 1 ≤ x.1.val by omega)
    rw [Nat.add_mul, one_mul] at hm
    omega

private theorem match_order {x y : Site R R} {s : ℕ}
    (m : Match ({x} : Finset (Site R R)) ({y} : Finset (Site R R)) s)
    (hm : m.sameGrid = true) (hs : ∀ j, m.sign j = 1)
    (z : neighbourhood ({x} : Finset (Site R R)) s) :
    ((siteLabel (z : Site R R)).val < (siteLabel x).val ↔
      (siteLabel (m.equiv z : Site R R)).val < (siteLabel y).val) ∧
    ((siteLabel (z : Site R R)).val < (siteLabel x).val + 1 ↔
      (siteLabel (m.equiv z : Site R R)).val < (siteLabel y).val + 1) := by
  let z₀ : neighbourhood ({x} : Finset (Site R R)) s :=
    ⟨x, by simp [neighbourhood, siteDist]⟩
  have hcenter : (m.equiv z₀ : Site R R) = y := match_center x y m
  have h0 := m.coordinate z 0
  have h1 := m.coordinate z 1
  have g0 := m.coordinate z₀ 0
  have g1 := m.coordinate z₀ 1
  simp only [hm, ite_true, hs, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 g0 g1
  rw [hcenter] at g0 g1
  change ((m.equiv z : Site R R).1.val : ℤ) = (z.val.1.val : ℤ) + m.shift 0 at h0
  change ((m.equiv z : Site R R).2.val : ℤ) = (z.val.2.val : ℤ) + m.shift 1 at h1
  change (y.1.val : ℤ) = (x.1.val : ℤ) + m.shift 0 at g0
  change (y.2.val : ℤ) = (x.2.val : ℤ) + m.shift 1 at g1
  constructor
  · simp only [label_lt_iff]
    omega
  · have hlt : (siteLabel y).val < (siteLabel (m.equiv z : Site R R)).val ↔
        (siteLabel x).val < (siteLabel (z : Site R R)).val := by
      simp only [label_lt_iff]
      omega
    omega

private theorem forward_match {τ C agr : ℝ} {s₀ s : ℕ}
    {G : Config (Site R R) n → ℝ} (hG : IncrementMatch true τ C agr s₀ G G)
    (hτ : 0 < τ) (hs : s₀ ≤ s) (P Q : ShortStep τ R n) (x y : Site R R)
    (m : Match ({x} : Finset (Site R R)) ({y} : Finset (Site R R)) s)
    (hm : m.sameGrid = true) (hsign : ∀ j, m.sign j = 1)
    (h₀ : m.agree P.old Q.old) (h₁ : m.agree P.new Q.new) :
    |forwardDensity G P x - forwardDensity G Q y| ≤ C * Real.exp (-agr * s) := by
  have hc (T : ShortStep τ R n) (i : ℕ) : mix T i ∈ chart τ :=
    fun e => (mix_chart hτ T i e).trans (by linarith)
  have hoff (T : ShortStep τ R n) (z : Site R R) :
      ∀ w ∉ ({z} : Finset (Site R R)),
        mix T (siteLabel z).val w = mix T ((siteLabel z).val + 1) w := by
    intro w hw
    rw [mix_next, Function.update_of_ne (by simpa using hw)]
  have hmix (i : ℕ) (j : ℕ)
      (h : ∀ z : neighbourhood ({x} : Finset (Site R R)) s,
        ((siteLabel (z : Site R R)).val < i ↔
          (siteLabel (m.equiv z : Site R R)).val < j)) :
      m.agree (mix P i) (mix Q j) := by
    intro z
    simp only [mix, h z]
    split
    · exact h₁ z
    · exact h₀ z
  have h := hG {x} {y} s hs m hm _ _ _ _
    (hc P _) (hc P _) (hc Q _) (hc Q _) (hoff P x) (hoff Q y)
    (hmix _ _ fun z => (match_order m hm hsign z).1)
    (hmix _ _ fun z => (match_order m hm hsign z).2)
  simpa [forwardDensity] using h

theorem density_match {τ C c agr : ℝ} {s₀ s : ℕ}
    {G : Config (Site R R) n → ℝ} (hG : IsRegularEnergy τ C c G)
    (hM : IncrementMatch true τ C agr s₀ G G)
    (hτ : 0 < τ) (hτ1 : τ < 1) (hC : 0 ≤ C) (ha : 0 ≤ agr)
    (P Q : ShortStep τ R n) (x y : Site R R)
    (m : Match ({x} : Finset (Site R R)) ({y} : Finset (Site R R)) s)
    (hm : m.sameGrid = true) (hsign : ∀ j, m.sign j = 1)
    (h₀ : m.agree P.old Q.old) (h₁ : m.agree P.new Q.new) :
    |density G P x - density G Q y| ≤
      2 * C * Real.exp (agr * s₀) * Real.exp (-agr * s) := by
  by_cases hs : s₀ ≤ s
  · have hf := abs_le.mp (forward_match hM hτ hs P Q x y m hm hsign h₀ h₁)
    have hr := abs_le.mp (forward_match hM hτ hs P.reverse Q.reverse x y m hm hsign h₁ h₀)
    have hb : |density G P x - density G Q y| ≤ C * Real.exp (-agr * s) :=
      abs_le.mpr ⟨by unfold density; linarith, by unfold density; linarith⟩
    have he : 1 ≤ Real.exp (agr * s₀) := Real.one_le_exp_iff.mpr (by positivity)
    refine hb.trans ?_
    nlinarith [mul_nonneg hC (Real.exp_nonneg (-agr * s)),
      mul_nonneg (mul_nonneg hC (Real.exp_nonneg (-agr * s))) (sub_nonneg.mpr he)]
  · have hb := abs_sub_le (density G P x) (0 : ℝ) (density G Q y)
    simp only [sub_zero, zero_sub, abs_neg] at hb
    have h₁' := density_bound G hG hτ hτ1 hC P x
    have h₂' := density_bound G hG hτ hτ1 hC Q y
    have he : 1 ≤ Real.exp (agr * s₀) * Real.exp (-agr * s) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have hss : (s : ℝ) ≤ s₀ := by exact_mod_cast (show s ≤ s₀ by omega)
      nlinarith
    calc
      _ ≤ 2 * C := by linarith
      _ ≤ _ := by
        rw [mul_assoc]
        nlinarith [mul_nonneg hC (sub_nonneg.mpr he)]

private theorem swap_isometry (a b : Sph n) :
    ∃ g : Amb n ≃ₗᵢ[ℝ] Amb n, g a = (b : Amb n) ∧ g b = (a : Amb n) := by
  let u : Amb n := (a : Amb n) + b
  let v : Amb n := (a : Amb n) - b
  let g := (ℝ ∙ u).reflection
  have hu : g u = u := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_span_singleton_self _)
  have hv : g v = -v := by
    apply Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [u, v, inner_add_left, inner_sub_right, real_inner_comm (a : Amb n) b]
    ring
  refine ⟨g, ?_, ?_⟩
  · have he : (a : Amb n) = (1 / 2 : ℝ) • (u + v) := by dsimp [u, v]; module
    calc
      g (a : Amb n) = g ((1 / 2 : ℝ) • (u + v)) := congrArg g he
      _ = b := by rw [map_smul, map_add, hu, hv]; dsimp [u, v]; module
  · have he : (b : Amb n) = (1 / 2 : ℝ) • (u - v) := by dsimp [u, v]; module
    calc
      g (b : Amb n) = g ((1 / 2 : ℝ) • (u - v)) := congrArg g he
      _ = a := by rw [map_smul, map_sub, hu, hv]; dsimp [u, v]; module

theorem density_constant {τ C c : ℝ} {G : Config (Site R R) n → ℝ}
    (hG : IsRegularEnergy τ C c G) (hτ : 0 < τ) (P : ShortStep τ R n)
    (a b : Sph n) (h₀ : ∀ z, P.old z = a) (h₁ : ∀ z, P.new z = b)
    (x : Site R R) : density G P x = 0 := by
  obtain ⟨g, hg₀, hg₁⟩ := swap_isometry a b
  have hm (i : ℕ) : rotConfig g (mix P i) = mix P.reverse i := by
    funext z
    apply Subtype.ext
    simp only [rotConfig, rotSpin, mix, ShortStep.reverse, h₀, h₁]
    split <;> simp_all
  have he (i : ℕ) : G (mix P.reverse i) = G (mix P i) := by
    rw [← hm]
    exact hG.2.1 g _ (fun e => (mix_chart hτ P i e).trans (by linarith))
  simp [density, forwardDensity, he]

/-- The same-grid identity comparison needs no margin at the cut. -/
def identityMatch (x : Site R R) (s : ℕ) :
    Match ({x} : Finset (Site R R)) ({x} : Finset (Site R R)) s where
  equiv := Equiv.refl _
  changed _ := Iff.rfl
  adjacency _ _ := Iff.rfl
  sign _ := 1
  shift _ := 0
  sign_ok _ := Or.inl rfl
  sameGrid := true
  same_side _ := rfl
  cross h := by cases h
  coordinate z j := by simp
  margin z hz j hj := by simp at hj
  target_margin z hz j h hj := by simp at hj

theorem density_local {τ C c agr : ℝ} {s₀ s : ℕ}
    {G : Config (Site R R) n → ℝ} (hG : IsRegularEnergy τ C c G)
    (hM : IncrementMatch true τ C agr s₀ G G)
    (hτ : 0 < τ) (hτ1 : τ < 1) (hC : 0 ≤ C) (ha : 0 ≤ agr)
    (P Q : ShortStep τ R n) (x : Site R R)
    (h : ∀ z, siteDist z x ≤ s → P.old z = Q.old z ∧ P.new z = Q.new z) :
    |density G P x - density G Q x| ≤
      2 * C * Real.exp (agr * s₀) * Real.exp (-agr * s) := by
  apply density_match hG hM hτ hτ1 hC ha P Q x x (identityMatch x s) rfl (fun _ => rfl)
  · intro z
    have hz : siteDist z.val x ≤ s := by simpa [neighbourhood] using z.property
    exact (h z hz).1
  · intro z
    have hz : siteDist z.val x ≤ s := by simpa [neighbourhood] using z.property
    exact (h z hz).2

end

end SigmaModel.CompactBoundary
