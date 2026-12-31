module

public import SigmaModel.Proofs.Compact.Quartic.Taylor
public import SigmaModel.Proofs.Compact.Fold.FoldContract
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# Weighted Taylor estimates for ConditionalLocalMinimum
P2:L3110–3125. Integration along a path retains decay away from a fixed label.
-/

public section

open Set SigmaModel.Compact

namespace SigmaModel.ConditionalLocalMinimum

noncomputable section

open CompactQuartic

/-- Integrating a localized higher derivative along a path loses half its decay, with
a cost given by the weighted sum of the site velocities. -/
theorem integrate_site_jet {R n m : ℕ} [NeZero R]
    {F : (Site R R → Amb n) → ℝ} {P : ℝ → Site R R → Amb n}
    {o : Site R R} {r B A : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hP : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ P s)
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (m + 1 : ℕ) F (P s))
    (hzero : iteratedFDeriv ℝ m F (P 0) = 0)
    (hspeed : ∀ s ∈ Icc (0 : ℝ) 1,
      ∑ x, Real.exp (-(r / 2) * siteDist o x) * ‖deriv P s x‖ ≤ A)
    (hjet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (I : Fin (m + 1) → Site R R)
      (v : Fin (m + 1) → Amb n), (∃ i, I i = o) → (∀ i, ‖v i‖ ≤ 1) →
      |iteratedFDeriv ℝ (m + 1) F (P s) (fun i => Pi.single (I i) (v i))| ≤
        B * Real.exp (-r * diameter I))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (I : Fin m → Site R R) (v : Fin m → Amb n)
    (ho : ∃ i, I i = o) (hv : ∀ i, ‖v i‖ ≤ 1) :
    |iteratedFDeriv ℝ m F (P t) (fun i => Pi.single (I i) (v i))| ≤
      B * A * Real.exp (-(r / 2) * diameter I) := by
  classical
  let a : Fin m → Site R R → Amb n := fun i => Pi.single (I i) (v i)
  let G (s : ℝ) := iteratedFDeriv ℝ m F (P s) a
  let H (s : ℝ) := iteratedFDeriv ℝ (m + 1) F (P s)
  let b := B * A * Real.exp (-(r / 2) * diameter I)
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt G (H s (Fin.cons (deriv P s) a)) s :=
    jet_path_derivative a (hF s hs) (hP s hs)
  have hterm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : Site R R) :
      |H s (Fin.cons (Pi.single x (deriv P s x)) a)| ≤
        (B * Real.exp (-(r / 2) * diameter I)) *
          (Real.exp (-(r / 2) * siteDist o x) * ‖deriv P s x‖) := by
    have hh := cons_single_bound (H s) I v x (deriv P s x)
      (B := B * Real.exp (-r * diameter (Fin.cons x I))) (fun w hw => by
        obtain ⟨i, hi⟩ := ho
        have he := hjet s hs (Fin.cons x I) (Fin.cons w v)
          ⟨i.succ, by simp [hi]⟩ (fun j => Fin.cases (by simpa) (fun k => by
            simpa using hv k) j)
        have heq : (fun j : Fin (m + 1) =>
            (Pi.single ((Fin.cons x I : Fin (m + 1) → Site R R) j)
              ((Fin.cons w v : Fin (m + 1) → Amb n) j) : Site R R → Amb n)) =
            Fin.cons (Pi.single x w) a := by
          funext j
          exact Fin.cases (by simp [a]) (fun k => by simp [a]) j
        rwa [heq] at he)
    have h₁ : (diameter I : ℝ) ≤ diameter (Fin.cons x I) :=
      by exact_mod_cast diameter_cons_ge I x
    have h₂ : (siteDist o x : ℝ) ≤ diameter (Fin.cons x I) :=
      by exact_mod_cast diameter_cons_dist I x o ho
    have hexp : Real.exp (-r * diameter (Fin.cons x I)) ≤
        Real.exp (-(r / 2) * diameter I) * Real.exp (-(r / 2) * siteDist o x) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith
    exact hh.trans (by calc
      _ ≤ ‖deriv P s x‖ * (B * (Real.exp (-(r / 2) * diameter I) *
          Real.exp (-(r / 2) * siteDist o x))) := by gcongr
      _ = _ := by ring)
  have hder (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖H s (Fin.cons (deriv P s) a)‖ ≤ b := by
    rw [sum_cons_single, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun x _ => hterm s hs x).trans ?_)
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hspeed s hs) (by positivity)).trans_eq (by
      dsimp [b]
      ring)
  have hg0 : G 0 = 0 := by simp [G, hzero]
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
    (fun s hs => (hd s hs).hasDerivWithinAt)
    (fun s hs => hder s ⟨hs.1, hs.2.le⟩) t ht
  rw [hg0, sub_zero, Real.norm_eq_abs, sub_zero] at hmv
  exact hmv.trans (mul_le_of_le_one_right (by dsimp [b]; positivity) ht.2)

/-- A weighted displacement from the spin at the differentiation site controls the
first derivative of a quartically flat local function. -/
theorem weighted_quartic_force {n : ℕ} (hn : 3 ≤ n)
    {B r : ℝ} (hB : 0 < B) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) [NeZero R] (τ : ℝ)
      (W : Config (Site R R) n → ℝ), IsRegularEnergy τ B r W →
      (∀ e : Sph n, ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
        iteratedFDeriv ℝ m (normalizedExtension W) (aligned e) = 0) →
      ∀ q' ∈ chart τ, ∀ (o : Site R R) (w : Amb n), ‖w‖ ≤ 1 →
        |jet W q' ![o] ![w]| ≤ C *
          (∑ x, Real.exp (-(r / 8) * siteDist o x) * ‖(q' x : Amb n) - q' o‖) ^ 3 := by
  classical
  obtain ⟨D, hD, hfold⟩ := CompactFoldContract.proof n hn
  refine ⟨B * D ^ 3 + 8 * B * Real.exp r, by positivity, ?_⟩
  intro R _ τ W hW hflat Q hQ o w hw
  let P (s : ℝ) (x : Site R R) := compactFoldContract (Q o) (Q x) s
  let F := normalizedExtension W
  let M := ∑ x, Real.exp (-(r / 8) * siteDist o x) * ‖(Q x : Amb n) - Q o‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => by positivity
  have hP (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∃ U : Config (Site R R) n, U ∈ chart τ ∧ P s = fun x => (U x : Amb n) := by
    let U (x : Site R R) : Sph n :=
      ⟨P s x, mem_sphere_zero_iff_norm.mpr (((hfold (Q o) (Q x) (Q x)).1 s hs).1)⟩
    exact ⟨U, fun e => (((hfold (Q o) (Q e.1) (Q e.tip)).1 s hs).2.1).trans_lt (hQ e),
      rfl⟩
  have hdp (s : ℝ) :
      HasDerivAt P (fun x => deriv (compactFoldContract (Q o) (Q x)) s) s :=
    hasDerivAt_pi.mpr fun x => (fold_differentiable (Q o) (Q x) s).hasDerivAt
  have hf (m : ℕ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ (m + 1 : ℕ) F (P s) := by
    obtain ⟨U, hU, he⟩ := hP s hs
    rw [he]
    exact (smooth_at_config hW.1 hU).of_le (by simp)
  have hz (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 3) : iteratedFDeriv ℝ m F (P 0) = 0 := by
    have he : P 0 = aligned (Q o) := funext fun x => (hfold (Q o) (Q x) (Q x)).2.1
    rw [he]
    exact hflat _ m hm hm'
  have hs (a : ℝ) (ha : r / 8 ≤ a) (s : ℝ) (hst : s ∈ Icc (0 : ℝ) 1) :
      ∑ x, Real.exp (-a * siteDist o x) * ‖deriv P s x‖ ≤ D * M := by
    rw [(hdp s).deriv, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hv := ((hfold (Q o) (Q x) (Q x)).1 s hst).2.2
    have he : Real.exp (-a * siteDist o x) ≤ Real.exp (-(r / 8) * siteDist o x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) (Nat.cast_nonneg _))
    exact (mul_le_mul he hv (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h₄ (s : ℝ) (hst : s ∈ Icc (0 : ℝ) 1) (I : Fin 4 → Site R R)
      (u : Fin 4 → Amb n) (_ : ∃ j, I j = o) (hu : ∀ j, ‖u j‖ ≤ 1) :
      |iteratedFDeriv ℝ 4 F (P s) (fun j => Pi.single (I j) (u j))| ≤
        B * Real.exp (-r * diameter I) := by
    obtain ⟨U, hU, he⟩ := hP s hst
    rw [he]
    exact hW.2.2.1 U hU 4 (by decide) le_rfl I u hu
  have h₃ := integrate_site_jet (m := 3) hr.le hB.le (mul_nonneg hD.le hM)
    (fun s _ => (hdp s).differentiableAt) (hf 3) (hz 3 (by decide) le_rfl)
    (hs (r / 2) (by linarith)) h₄
  have h₂ := integrate_site_jet (m := 2) (show 0 ≤ r / 2 by positivity)
    (show 0 ≤ B * (D * M) by positivity) (mul_nonneg hD.le hM)
    (fun s _ => (hdp s).differentiableAt) (hf 2) (hz 2 (by decide) (by decide))
    (hs (r / 2 / 2) (by linarith)) h₃
  have h₁ := integrate_site_jet (m := 1) (show 0 ≤ r / 2 / 2 by positivity)
    (show 0 ≤ B * (D * M) * (D * M) by positivity) (mul_nonneg hD.le hM)
    (fun s _ => (hdp s).differentiableAt) (hf 1) (hz 1 le_rfl (by decide))
    (hs (r / 2 / 2 / 2) (by linarith)) h₂
  have ht : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨U, hU, he⟩ := hP 1 ht
  have hjetU : |jet W U ![o] ![w]| ≤ B * D ^ 3 * M ^ 3 := by
    have h := h₁ 1 ht ![o] ![w] ⟨0, rfl⟩ (fun i => by fin_cases i; exact hw)
    rw [he] at h
    refine h.trans ?_
    refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)).trans_eq ?_
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    · ring
  let S := Finset.univ.filter fun x : Site R R => Q x ≠ U x
  have herr : |jet W Q ![o] ![w] - jet W U ![o] ![w]| ≤
      8 * B * Real.exp r * M ^ 3 := by
    by_cases hS : S.Nonempty
    · obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image S (siteDist o) hS
      let l := siteDist o x
      have hchanged : (1 / 2 : ℝ) < ‖(Q x : Amb n) - Q o‖ := by
        by_contra! hh
        apply (Finset.mem_filter.mp hx).2
        apply Subtype.ext
        exact ((hfold (Q o) (Q x) (Q x)).2.2 (fold_agrees_of_chord hh)).symm.trans
          (congrFun he x)
      have hl : 1 ≤ l := by
        by_contra! hh
        have hx' := (Bg.PathGeometry.dist_zero_iff o x).mp (by omega : siteDist o x = 0)
        subst x
        norm_num at hchanged
      have hagree (y : Site R R) (hy : siteDist y o ≤ l - 1) : Q y = U y := by
        by_contra hh
        rw [Bg.PathGeometry.dist_comm] at hy
        have h := hmin y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
        omega
      have hlocal := hW.2.2.2 Q hQ U hU 1 le_rfl (by decide) ![o] ![w]
        (fun i => by fin_cases i; exact hw) 0 (l - 1) (by simpa using hagree)
      have hlow : (1 / 2 : ℝ) * Real.exp (-(r / 8) * l) ≤ M := by
        calc
          _ ≤ Real.exp (-(r / 8) * l) * ‖(Q x : Amb n) - Q o‖ := by
            rw [mul_comm (1 / 2 : ℝ)]
            gcongr
          _ ≤ M := Finset.single_le_sum
            (f := fun y => Real.exp (-(r / 8) * siteDist o y) * ‖(Q y : Amb n) - Q o‖)
            (fun _ _ => by positivity) (Finset.mem_univ x)
      have hpow := pow_le_pow_left₀ (by positivity :
        0 ≤ (1 / 2 : ℝ) * Real.exp (-(r / 8) * l)) hlow 3
      rw [mul_pow, ← Real.exp_nat_mul] at hpow
      have hexp : Real.exp (-r * ((l - 1 : ℕ) : ℝ)) ≤
          Real.exp r * Real.exp (-(r / 8) * l * 3) := by
        rw [← Real.exp_add, Real.exp_le_exp, Nat.cast_sub hl, Nat.cast_one]
        nlinarith [Nat.cast_nonneg (α := ℝ) l]
      refine hlocal.trans ?_
      calc
        _ ≤ B * (Real.exp r * Real.exp (-(r / 8) * l * 3)) := by gcongr
        _ = (8 * B * Real.exp r) * ((1 / 2 : ℝ) ^ 3 *
            Real.exp (-(r / 8) * l * 3)) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          simpa [mul_comm] using hpow
    · have hQU : Q = U := by
        funext x
        by_contra hx
        exact hS ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      rw [hQU, sub_self, abs_zero]
      positivity
  calc
    |jet W Q ![o] ![w]| ≤ |jet W Q ![o] ![w] - jet W U ![o] ![w]| +
        |jet W U ![o] ![w]| := by
      simpa using abs_sub_le (jet W Q ![o] ![w]) (jet W U ![o] ![w]) 0
    _ ≤ _ := (add_le_add herr hjetU).trans_eq (by ring)

end

end SigmaModel.ConditionalLocalMinimum
