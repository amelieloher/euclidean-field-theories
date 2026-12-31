module

public import SigmaModel.Proofs.Stiff.RegularAgreement.Jets
public import SigmaModel.Proofs.Compact.LocalCentres.Decay
public import SigmaModel.Statements.Stiff.RegularBounds

/-!
# RegularAgreementEstimate: from locality of the output jets to the estimate

P2:L2695–2706, for one energy on one torus. The input is locality of the jets of the whole
energy through order seven on the chart of radius `3τ/2`. The quadratic form is subtracted,
the orders through seven are interpolated with the size bounds, which gives the factor
`√(1+M')`, and order eight follows from order seven and a bound of the ninth derivative.
-/

public section

open SigmaModel.Compact SigmaModel.Pred
open scoped Topology

namespace SigmaModel.RegularAgreement

variable {R n : ℕ} [NeZero R]

/-- Jets are multilinear in their directions. -/
theorem jet_smul_directions (U : Config (Site R R) n → ℝ) (q : Config (Site R R) n)
    {m : ℕ} (I : Fin m → Site R R) (v : Fin m → Amb n) (c : ℝ) :
    jet U q I (fun k => c • v k) = c^m * jet U q I v := by
  unfold jet
  have h : (fun k => (Pi.single (I k) (c • v k) : Site R R → Amb n)) =
      fun k => c • (Pi.single (I k) (v k) : Site R R → Amb n) := by
    funext k
    exact Pi.single_smul' (I k) c (v k)
  rw [h, ContinuousMultilinearMap.map_smul_univ]
  simp

/-- A bound of the jets on directions of norm one, on directions of norm two. -/
theorem abs_jet_le_two {m : ℕ} (U : Config (Site R R) n → ℝ) (q : Config (Site R R) n)
    (I : Fin m → Site R R) {A : ℝ}
    (hA : ∀ v : Fin m → Amb n, (∀ k, ‖v k‖ ≤ 1) → |jet U q I v| ≤ A)
    (u : Fin m → Amb n) (hu : ∀ k, ‖u k‖ ≤ 2) : |jet U q I u| ≤ 2^m * A := by
  have he : u = fun k => (2 : ℝ) • ((2 : ℝ)⁻¹ • u k) := by
    funext k
    rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  rw [he, jet_smul_directions, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2^m)]
  refine mul_le_mul_of_nonneg_left (hA _ fun k => ?_) (by positivity)
  rw [norm_smul, norm_inv, Real.norm_ofNat]
  linarith [hu k]

omit [NeZero R] in
private theorem chart_mono {r s : ℝ} (h : r ≤ s) :
    (chart r : Set (Config (Site R R) n)) ⊆ chart s :=
  fun _ hq e => (hq e).trans_le h

private theorem norm_hat_add_sub_le {x z : Amb n} (hx : ‖x‖ = 1) (hz : ‖z‖ < 1) :
    x + z ≠ 0 ∧ ‖hat (x + z) - x‖ ≤ 2 * ‖z‖ ∧ 1 - ‖z‖ ≤ ‖x + z‖ ∧ ‖x + z‖ ≤ 1 + ‖z‖ := by
  have hlo : 1 - ‖z‖ ≤ ‖x + z‖ := by
    have h := norm_sub_norm_le x (-z)
    rwa [norm_neg, sub_neg_eq_add, hx] at h
  have hhi : ‖x + z‖ ≤ 1 + ‖z‖ := hx ▸ norm_add_le x z
  have hpos : 0 < ‖x + z‖ := by linarith
  have hne : x + z ≠ 0 := norm_pos_iff.mp hpos
  have h1 : ‖hat (x + z) - (x + z)‖ ≤ ‖z‖ := by
    have he : hat (x + z) - (x + z) = (‖x + z‖⁻¹ - 1) • (x + z) := by
      unfold hat
      rw [sub_smul, one_smul]
    have hm : (‖x + z‖⁻¹ - 1) * ‖x + z‖ = 1 - ‖x + z‖ := by
      rw [sub_mul, inv_mul_cancel₀ hpos.ne', one_mul]
    have ha : |‖x + z‖⁻¹ - 1| * ‖x + z‖ = |1 - ‖x + z‖| := by
      rw [← hm, abs_mul, abs_norm]
    rw [he, norm_smul, Real.norm_eq_abs, ha, abs_le]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hne, ?_, hlo, hhi⟩
  calc ‖hat (x + z) - x‖ = ‖(hat (x + z) - (x + z)) + z‖ := by congr 1; abel
    _ ≤ ‖hat (x + z) - (x + z)‖ + ‖z‖ := norm_add_le _ _
    _ ≤ 2 * ‖z‖ := by linarith

/-- A unit field moved at one site: the direction stays in the chart of radius `3τ/2`, and
the jets at the moved ambient point are jets at the direction. -/
private theorem moved_field (U : Config (Site R R) n → ℝ) {τ s : ℝ} (hτ1 : τ ≤ 1)
    (hs : 0 ≤ s) (hsτ : s ≤ τ/8) (V : Config (Site R R) n) (hV : V ∈ chart τ)
    (o : Site R R) (v : Amb n) (hv : ‖v‖ ≤ 1) :
    ∃ N : Config (Site R R) n, N ∈ chart (3*τ/2) ∧
      (fun x => (V x : Amb n)) + s • (Pi.single o v : Site R R → Amb n)
        ∈ ambientChart (chart (2*τ)) ∧
      (∀ x, (N x : Amb n) =
        hat ((V x : Amb n) + s • (Pi.single o v : Site R R → Amb n) x)) ∧
      ∀ (k : ℕ) (J : Fin k → Site R R) (u : Fin k → Amb n),
        iteratedFDeriv ℝ k (normalizedExtension U)
          ((fun x => (V x : Amb n)) + s • (Pi.single o v : Site R R → Amb n))
          (fun j => Pi.single (J j) (u j)) =
        jet U N J (fun j =>
          ‖(V (J j) : Amb n) + s • (Pi.single o v : Site R R → Amb n) (J j)‖⁻¹ • u j) ∧
        ∀ j, (∀ j, ‖u j‖ ≤ 1) →
          ‖‖(V (J j) : Amb n) + s • (Pi.single o v : Site R R → Amb n) (J j)‖⁻¹ • u j‖ ≤ 2 := by
  set w : Site R R → Amb n :=
    (fun x => (V x : Amb n)) + s • (Pi.single o v : Site R R → Amb n) with hw
  have hwx : ∀ x, w x = (V x : Amb n) + s • (Pi.single o v : Site R R → Amb n) x :=
    fun x => rfl
  have hz : ∀ x, ‖s • (Pi.single o v : Site R R → Amb n) x‖ ≤ s := by
    intro x
    have h1 : ‖(Pi.single o v : Site R R → Amb n) x‖ ≤ 1 := by
      rw [Pi.single_apply]
      split_ifs
      · exact hv
      · simp
    rw [norm_smul, Real.norm_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_left h1 hs).trans_eq (mul_one s)
  have hunit : ∀ x, ‖(V x : Amb n)‖ = 1 := by
    intro x
    exact mem_sphere_zero_iff_norm.mp (V x).property
  have hs1 : s < 1 := by linarith
  have hfacts := fun x => norm_hat_add_sub_le (hunit x) ((hz x).trans_lt hs1)
  have hne : ∀ x, w x ≠ 0 := fun x => (hfacts x).1
  set N : Config (Site R R) n := fun x => unitSpin (w x) (hne x) with hN
  have hNc : ∀ x, (N x : Amb n) = hat (w x) := fun x => rfl
  have hclose : ∀ x, ‖(N x : Amb n) - (V x : Amb n)‖ ≤ 2*s := by
    intro x
    exact (hfacts x).2.1.trans (mul_le_mul_of_nonneg_left (hz x) zero_le_two)
  have hchart : N ∈ chart (3*τ/2) := by
    intro e
    have h1 : chord N e ≤ chord V e + 2*s + 2*s := by
      unfold chord
      have he : (N e.1 : Amb n) - (N e.tip : Amb n) =
          ((V e.1 : Amb n) - (V e.tip : Amb n)) + ((N e.1 : Amb n) - (V e.1 : Amb n))
            - ((N e.tip : Amb n) - (V e.tip : Amb n)) := by abel
      rw [he]
      exact (norm_sub_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl (hclose _))) (hclose _))
    have h2 := hV e
    linarith
  have hτ0 : 0 ≤ τ := by linarith
  have hmem : w ∈ ambientChart (chart (2*τ)) :=
    ⟨hne, chart_mono (by linarith : 3*τ/2 ≤ 2*τ) hchart⟩
  refine ⟨N, hchart, hmem, hNc, fun k J u => ⟨?_, ?_⟩⟩
  · have hpos : ∀ x, 0 < ‖w x‖⁻¹ := fun x => inv_pos.mpr (norm_pos_iff.mpr (hne x))
    rw [iteratedFDeriv_normalizedExtension_smul U hpos]
    unfold jet
    have h1 : (fun x => ‖w x‖⁻¹ • w x) = fun x => (N x : Amb n) := rfl
    have h2 : (fun j x => ‖w x‖⁻¹ • (Pi.single (J j) (u j) : Site R R → Amb n) x) =
        fun j => (Pi.single (J j) (‖w (J j)‖⁻¹ • u j) : Site R R → Amb n) := by
      funext j x
      by_cases hx : x = J j
      · subst hx
        simp
      · simp [hx]
    rw [h1, h2]
    rfl
  · intro j hu
    have hlow : (1:ℝ)/2 ≤ ‖w (J j)‖ := by
      have h := (hfacts (J j)).2.2.1
      have h' := hz (J j)
      rw [hwx]
      linarith
    change ‖‖w (J j)‖⁻¹ • u j‖ ≤ 2
    rw [norm_smul, norm_inv, norm_norm]
    have hinv : ‖w (J j)‖⁻¹ ≤ 2 := by
      have h := inv_anti₀ (by norm_num : (0:ℝ) < 1/2) hlow
      norm_num at h ⊢
      exact h
    exact (mul_le_mul hinv (hu j) (norm_nonneg _) zero_le_two).trans_eq (mul_one 2)

/-- Order eight from order seven at nearby fields and a bound of the ninth derivative
(P2:L2701–2705). -/
private theorem order_eight (U : Config (Site R R) n → ℝ) {τ crate X A : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hc : 0 < crate)
    (hU : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (normalizedExtension U)
      (ambientChart (chart (2*τ))))
    (hnine : ∀ q ∈ chart (2*τ), ∀ (J : Fin 9 → Site R R) (u : Fin 9 → Amb n),
      (∀ k, ‖u k‖ ≤ 1) → |jet U q J u| ≤ A)
    (hloc : ∀ q ∈ chart (3*τ/2), ∀ q' ∈ chart (3*τ/2),
      ∀ (J : Fin 7 → Site R R) (u : Fin 7 → Amb n), (∀ k, ‖u k‖ ≤ 1) →
      ∀ i l, (∀ y, siteDist y (J i) ≤ l → q y = q' y) →
      |jet U q J u - jet U q' J u| ≤ X * Real.exp (-crate * l))
    (V V' : Config (Site R R) n) (hV : V ∈ chart τ) (hV' : V' ∈ chart τ)
    (I : Fin 8 → Site R R) (v : Fin 8 → Amb n) (hv : ∀ k, ‖v k‖ ≤ 1)
    (i : Fin 8) (hi : i ≠ 0) (l : ℕ) (hI : ∀ k, siteDist (I k) (I i) ≤ l)
    (hagree : ∀ y, siteDist y (I i) ≤ l → V y = V' y) :
    |jet U V I v - jet U V' I v| ≤
      (2048*X/τ + 128*A) * Real.exp (-(crate/2) * l) := by
  set e : Site R R → Amb n := Pi.single (I 0) (v 0) with he
  set J : Fin 7 → Site R R := fun k => I k.succ with hJ
  set t : Fin 7 → Site R R → Amb n := fun k => Pi.single (I k.succ) (v k.succ) with ht
  set f := normalizedExtension U with hf
  set w : ℝ → Site R R → Amb n := fun s => (fun x => (V x : Amb n)) + s • e with hw
  set w' : ℝ → Site R R → Amb n := fun s => (fun x => (V' x : Amb n)) + s • e with hw'
  set h : ℝ := τ/8 * Real.exp (-(crate/2) * l) with hh
  have hexp1 : Real.exp (-(crate/2) * l) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : (0:ℝ) ≤ l := Nat.cast_nonneg _
    nlinarith
  have hh0 : 0 < h := mul_pos (by linarith) (Real.exp_pos _)
  have hhτ : h ≤ τ/8 := mul_le_of_le_one_right (by linarith) hexp1
  have hsm : ∀ z ∈ ambientChart (chart (n := n) (R := R) (2*τ)), ∀ k : ℕ,
      ContDiffAt ℝ k f z := by
    intro z hz k
    have ho := CompactLocalCentres.isOpen_ambientChart _
      (CompactLocalCentres.isOpen_chart (n := n) (R := R) (2*τ))
    exact (hU.contDiffAt (ho.mem_nhds hz)).of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
  have hmove := fun (s : ℝ) (hs : s ∈ Set.Icc 0 h) =>
    moved_field U hτ1 hs.1 (hs.2.trans hhτ) V hV (I 0) (v 0) (hv 0)
  have hmove' := fun (s : ℝ) (hs : s ∈ Set.Icc 0 h) =>
    moved_field U hτ1 hs.1 (hs.2.trans hhτ) V' hV' (I 0) (v 0) (hv 0)
  have hsm1 : ∀ s ∈ Set.Icc 0 h, ∀ k : ℕ, ContDiffAt ℝ k f (w s) := by
    intro s hs k
    obtain ⟨N, _, hmem, _, _⟩ := hmove s hs
    exact hsm _ hmem k
  have hsm2 : ∀ s ∈ Set.Icc 0 h, ∀ k : ℕ, ContDiffAt ℝ k f (w' s) := by
    intro s hs k
    obtain ⟨N, _, hmem, _, _⟩ := hmove' s hs
    exact hsm _ hmem k
  set g₀ : ℝ → ℝ := fun s => iteratedFDeriv ℝ 7 f (w s) t - iteratedFDeriv ℝ 7 f (w' s) t
    with hg0
  set g₁ : ℝ → ℝ := fun s => iteratedFDeriv ℝ 8 f (w s) (Fin.cons e t)
    - iteratedFDeriv ℝ 8 f (w' s) (Fin.cons e t) with hg1
  set g₂ : ℝ → ℝ := fun s => iteratedFDeriv ℝ 9 f (w s) (Fin.cons e (Fin.cons e t))
    - iteratedFDeriv ℝ 9 f (w' s) (Fin.cons e (Fin.cons e t)) with hg2
  have hd0 : ∀ s ∈ Set.Icc 0 h, HasDerivAt g₀ (g₁ s) s := fun s hs =>
    (hasDerivAt_iteratedFDeriv_line _ e t s (hsm1 s hs _)).sub
      (hasDerivAt_iteratedFDeriv_line _ e t s (hsm2 s hs _))
  have hd1 : ∀ s ∈ Set.Icc 0 h, HasDerivAt g₁ (g₂ s) s := fun s hs =>
    (hasDerivAt_iteratedFDeriv_line _ e (Fin.cons e t) s (hsm1 s hs _)).sub
      (hasDerivAt_iteratedFDeriv_line _ e (Fin.cons e t) s (hsm2 s hs _))
  set J9 : Fin 9 → Site R R := Fin.cons (I 0) (Fin.cons (I 0) J) with hJ9
  set v9 : Fin 9 → Amb n := Fin.cons (v 0) (Fin.cons (v 0) fun k => v k.succ) with hv9
  have hdir9 : (Fin.cons e (Fin.cons e t) : Fin 9 → Site R R → Amb n) =
      fun j => Pi.single (J9 j) (v9 j) := by
    funext j
    refine Fin.cases rfl (fun j => ?_) j
    refine Fin.cases rfl (fun j => ?_) j
    rfl
  have hv9' : ∀ k, ‖v9 k‖ ≤ 1 := by
    intro k
    refine Fin.cases (hv 0) (fun k => ?_) k
    refine Fin.cases (hv 0) (fun k => ?_) k
    exact hv _
  have h2 : ∀ s ∈ Set.Icc 0 h, |g₂ s| ≤ 1024*A := by
    intro s hs
    obtain ⟨N, hN, _, _, hjet⟩ := hmove s hs
    obtain ⟨N', hN', _, _, hjet'⟩ := hmove' s hs
    have hb : ∀ (M : Config (Site R R) n), M ∈ chart (3*τ/2) →
        ∀ u : Fin 9 → Amb n, (∀ k, ‖u k‖ ≤ 2) → |jet U M J9 u| ≤ 2^9 * A := by
      intro M hM u hu
      exact abs_jet_le_two U M J9
        (fun u hu => hnine M (chart_mono (by linarith) hM) J9 u hu) u hu
    have e1 := (hjet 9 J9 v9).1
    have e2 := (hjet' 9 J9 v9).1
    have b1 := hb N hN _ (fun j => (hjet 9 J9 v9).2 j hv9')
    have b2 := hb N' hN' _ (fun j => (hjet' 9 J9 v9).2 j hv9')
    rw [← e1] at b1
    rw [← e2] at b2
    simp only [hg2, hdir9]
    exact (abs_sub _ _).trans ((add_le_add b1 b2).trans_eq (by ring))
  obtain ⟨k₀, hk₀⟩ := Fin.exists_succ_eq.mpr hi
  have hJo : ∀ k, siteDist (J k) (I i) ≤ l := fun k => hI k.succ
  have hJk : J k₀ = I i := by rw [hJ, ← hk₀]
  have h0 : ∀ s ∈ Set.Icc 0 h, |g₀ s| ≤ 128 * X * Real.exp (-crate * l) := by
    intro s hs
    obtain ⟨N, hN, _, hNc, hjet⟩ := hmove s hs
    obtain ⟨N', hN', _, hNc', hjet'⟩ := hmove' s hs
    set u := fun j => v (Fin.succ j) with hu
    have hu1 : ∀ j, ‖u j‖ ≤ 1 := fun j => hv _
    have hsame : (fun j => ‖(V (J j) : Amb n) + s • e (J j)‖⁻¹ • u j) =
        fun j => ‖(V' (J j) : Amb n) + s • e (J j)‖⁻¹ • u j := by
      funext j
      rw [hagree (J j) (hJo j)]
    have e1 := (hjet 7 J u).1
    have e2 := (hjet' 7 J u).1
    rw [← he, ← hsame] at e2
    have hNN : ∀ y, siteDist y (I i) ≤ l → N y = N' y := by
      intro y hy
      apply Subtype.ext
      rw [hNc, hNc', hagree y hy]
    set u' := fun j => ‖(V (J j) : Amb n) + s • e (J j)‖⁻¹ • u j with hu'
    have hu2 : ∀ j, ‖u' j‖ ≤ 2 := fun j => (hjet 7 J u).2 j hu1
    have hhalf : u' = fun k => (2 : ℝ) • ((2 : ℝ)⁻¹ • u' k) := by
      funext k
      rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
    have hb := hloc N hN N' hN' J (fun k => (2 : ℝ)⁻¹ • u' k) (fun k => by
      rw [norm_smul, norm_inv, Real.norm_ofNat]
      linarith [hu2 k]) k₀ l (fun y hy => hNN y (hJk ▸ hy))
    change |iteratedFDeriv ℝ 7 f (w s) t - iteratedFDeriv ℝ 7 f (w' s) t| ≤ _
    have e1' : iteratedFDeriv ℝ 7 f (w s) t = jet U N J u' := e1
    have e2' : iteratedFDeriv ℝ 7 f (w' s) t = jet U N' J u' := e2
    rw [e1', e2', hhalf, jet_smul_directions, jet_smul_directions U N', ← mul_sub,
      abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^7)]
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)
  have hlast := abs_deriv_le_of_two_values hh0 hd0 hd1 h2 (h0 0 ⟨le_rfl, hh0.le⟩)
    (h0 h ⟨hh0.le, le_rfl⟩)
  have hdir : (Fin.cons e t : Fin 8 → Site R R → Amb n) =
      fun j => Pi.single (I j) (v j) := by
    funext j
    refine Fin.cases rfl (fun j => ?_) j
    rfl
  have hg10 : g₁ 0 = jet U V I v - jet U V' I v := by
    simp only [hg1, hw, hw', zero_smul, add_zero, hdir]
    rfl
  rw [hg10] at hlast
  have hX0 : 0 ≤ X := by
    have h' := (abs_nonneg _).trans (h0 0 ⟨le_rfl, hh0.le⟩)
    have := Real.exp_pos (-crate * l)
    nlinarith
  have hA0 : 0 ≤ A := by
    have h' := (abs_nonneg _).trans (h2 0 ⟨le_rfl, hh0.le⟩)
    linarith
  have hsplit : Real.exp (-crate * l) =
      Real.exp (-(crate/2) * l) * Real.exp (-(crate/2) * l) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hfirst : 2 * (128 * X * Real.exp (-crate * l)) / h =
      (2048*X/τ) * Real.exp (-(crate/2) * l) := by
    rw [hsplit, hh]
    field_simp
    ring
  have hsecond : 1024*A*h ≤ 128*A * Real.exp (-(crate/2) * l) := by
    have h' : 1024*A*h = (128*A * Real.exp (-(crate/2) * l)) * τ := by
      rw [hh]
      ring
    rw [h']
    exact mul_le_of_le_one_right (mul_nonneg (by linarith) (Real.exp_nonneg _)) hτ1
  rw [hfirst] at hlast
  rw [add_mul]
  exact hlast.trans (add_le_add le_rfl hsecond)

/-- The agreement estimate for one energy `U` on one torus, from locality of its jets through
order seven, size bounds of the remainder, locality of the quadratic form and a bound of the
ninth derivative. -/
theorem agreement_of_locality (U : Config (Site R R) n → ℝ)
    (K : Matrix (Site R R) (Site R R) ℝ) {τ rate crate X Mx Q A : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hrate : 0 < rate) (hrc : rate ≤ crate)
    (hX : 0 ≤ X) (hMx : 0 ≤ Mx) (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    (hU : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (normalizedExtension U)
      (ambientChart (chart (2*τ))))
    (hquadsm : ∀ (q : Config (Site R R) n) (m : ℕ),
      ContDiffAt ℝ m (normalizedExtension (spinQuadratic (n := n) K))
        (fun z => (q z : Amb n)))
    (hquad : ∀ q q' : Config (Site R R) n, ∀ m, m ≤ 8 →
      ∀ (I : Fin m → Site R R) (v : Fin m → Amb n), (∀ k, ‖v k‖ ≤ 1) → ∀ i l,
      (∀ y, siteDist y (I i) ≤ l → q y = q' y) →
      |jet (spinQuadratic (n := n) K) q I v - jet (spinQuadratic (n := n) K) q' I v| ≤
        Q * Real.exp (-(rate/2) * l))
    (hsize : ∀ q ∈ chart τ, ∀ m, 1 ≤ m → m ≤ 8 →
      ∀ (I : Fin m → Site R R) (v : Fin m → Amb n), (∀ k, ‖v k‖ ≤ 1) →
      |jet (remainder K U) q I v| ≤ Mx * Real.exp (-rate * diameter I))
    (hloc : ∀ q ∈ chart (3*τ/2), ∀ q' ∈ chart (3*τ/2), ∀ m, 1 ≤ m → m ≤ 7 →
      ∀ (I : Fin m → Site R R) (v : Fin m → Amb n), (∀ k, ‖v k‖ ≤ 1) → ∀ i l,
      (∀ y, siteDist y (I i) ≤ l → q y = q' y) →
      |jet U q I v - jet U q' I v| ≤ X * Real.exp (-crate * l))
    (hnine : ∀ q ∈ chart (2*τ), ∀ (J : Fin 9 → Site R R) (u : Fin 9 → Amb n),
      (∀ k, ‖u k‖ ≤ 1) → |jet U q J u| ≤ A)
    (V V' : Config (Site R R) n) (hV : V ∈ chart τ) (hV' : V' ∈ chart τ)
    (m : ℕ) (hm1 : 1 ≤ m) (hm8 : m ≤ 8)
    (I : Fin m → Site R R) (v : Fin m → Amb n) (hv : ∀ k, ‖v k‖ ≤ 1)
    (i : Fin m) (l : ℕ) (hagree : ∀ y, siteDist y (I i) ≤ l → V y = V' y) :
    |jet (remainder K U) V I v - jet (remainder K U) V' I v| ≤
      Real.exp (-rate * l / 2) *
        (if m < 8 then Real.sqrt (X * (2*Mx+Q)) + Q
          else 2048*X/τ + 128*A + Q + 2*Mx) := by
  have hcr : 0 < crate := hrate.trans_le hrc
  have hhalf : -rate * (l:ℝ) / 2 = -(rate/2) * l := by ring
  rw [hhalf]
  set E := Real.exp (-(rate/2) * l) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hl0 : (0:ℝ) ≤ l := Nat.cast_nonneg _
  have hE1 : E ≤ 1 := by
    rw [hE, Real.exp_le_one_iff]
    nlinarith
  have hsplit : ∀ q : Config (Site R R) n, q ∈ chart τ → ∀ (k : ℕ)
      (J : Fin k → Site R R) (u : Fin k → Amb n),
      jet (remainder K U) q J u = jet U q J u - jet (spinQuadratic (n := n) K) q J u := by
    intro q hq k J u
    have he : normalizedExtension (remainder K U) =
        normalizedExtension U - normalizedExtension (spinQuadratic (n := n) K) := by
      funext z
      simp only [normalizedExtension, remainder, Pi.sub_apply]
      split_ifs <;> simp
    have hmem := CompactLocalCentres.ambientChart_coe _ q
      (chart_mono (by linarith : τ ≤ 2*τ) hq)
    have ho := CompactLocalCentres.isOpen_ambientChart _
      (CompactLocalCentres.isOpen_chart (n := n) (R := R) (2*τ))
    have h1 : ContDiffAt ℝ k (normalizedExtension U) (fun z => (q z : Amb n)) :=
      (hU.contDiffAt (ho.mem_nhds hmem)).of_le
        (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
    unfold jet
    rw [he, iteratedFDeriv_sub_apply h1 (hquadsm q k)]
    rfl
  have hQd := hquad V V' m hm8 I v hv i l hagree
  rw [hsplit V hV, hsplit V' hV']
  set a := jet U V I v - jet U V' I v with ha
  set b := jet (spinQuadratic (n := n) K) V I v - jet (spinQuadratic (n := n) K) V' I v
    with hb
  have hab : jet U V I v - jet (spinQuadratic (n := n) K) V I v -
      (jet U V' I v - jet (spinQuadratic (n := n) K) V' I v) = a - b := by
    rw [ha, hb]
    ring
  rw [hab]
  have hsum : |a - b| ≤ |jet (remainder K U) V I v| + |jet (remainder K U) V' I v| := by
    rw [← hab, hsplit V hV, hsplit V' hV']
    exact abs_sub _ _
  have hsz := fun q (hq : q ∈ chart (n := n) (R := R) τ) => hsize q hq m hm1 hm8 I v hv
  have hsz2 : |a - b| ≤ 2 * Mx * Real.exp (-rate * diameter I) :=
    hsum.trans ((add_le_add (hsz V hV) (hsz V' hV')).trans_eq (by ring))
  split_ifs with hm
  · have hm7 : m ≤ 7 := by omega
    have h1 := hloc V (chart_mono (by linarith) hV) V' (chart_mono (by linarith) hV')
      m hm1 hm7 I v hv i l hagree
    have h1' : |a| ≤ X * (E*E) := by
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hX)
      rw [hE, ← Real.exp_add, Real.exp_le_exp]
      nlinarith
    have h2 : |a| ≤ 2*Mx + Q := by
      have hd : Real.exp (-rate * diameter I) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : (0:ℝ) ≤ diameter I := Nat.cast_nonneg _
        nlinarith
      have h3 : |a - b| ≤ 2*Mx :=
        hsz2.trans (mul_le_of_le_one_right (by linarith) hd)
      have h4 : |b| ≤ Q := hQd.trans (mul_le_of_le_one_right hQ hE1)
      calc |a| = |(a - b) + b| := by rw [sub_add_cancel]
        _ ≤ |a - b| + |b| := abs_add_le _ _
        _ ≤ 2*Mx + Q := add_le_add h3 h4
    have h5 : |a| ≤ Real.sqrt (X * (2*Mx+Q)) * E := by
      have hsq : a^2 ≤ X * (2*Mx+Q) * E^2 := by
        have h6 := mul_le_mul h1' h2 (abs_nonneg _) (mul_nonneg hX (mul_nonneg hE0.le hE0.le))
        rw [← sq_abs, sq |a|]
        exact h6.trans_eq (by ring)
      have h7 := Real.abs_le_sqrt hsq
      rwa [Real.sqrt_mul (mul_nonneg hX (by linarith)), Real.sqrt_sq hE0.le] at h7
    calc |a - b| ≤ |a| + |b| := abs_sub _ _
      _ ≤ Real.sqrt (X * (2*Mx+Q)) * E + Q * E := add_le_add h5 hQd
      _ = _ := by ring
  · have hm' : m = 8 := by omega
    subst hm'
    have hbig : 0 ≤ 2048*X/τ + 128*A := by positivity
    by_cases hd : diameter I ≤ l
    · have hI : ∀ k, siteDist (I k) (I i) ≤ l := fun k =>
        (CompactLocalCentres.siteDist_le_diameter I k i).trans hd
      have h8 : |a| ≤ (2048*X/τ + 128*A) * Real.exp (-(crate/2) * l) := by
        have h7 := fun q hq q' hq' J u hu j r hr =>
          hloc q hq q' hq' 7 (by norm_num) le_rfl J u hu j r hr
        -- the displaced slot must differ from the centre of the agreement ball
        by_cases hi : i = 0
        · set σ : Equiv.Perm (Fin 8) := Equiv.swap 0 1 with hσ
          have hsym : ∀ q : Config (Site R R) n, q ∈ chart τ →
              jet U q (I ∘ σ) (v ∘ σ) = jet U q I v := by
            intro q hq
            have hmem := CompactLocalCentres.ambientChart_coe _ q
              (chart_mono (by linarith : τ ≤ 2*τ) hq)
            have ho := CompactLocalCentres.isOpen_ambientChart _
              (CompactLocalCentres.isOpen_chart (n := n) (R := R) (2*τ))
            have h1 : ContDiffAt ℝ (6+2 : ℕ) (normalizedExtension U)
                (fun z => (q z : Amb n)) :=
              (hU.contDiffAt (ho.mem_nhds hmem)).of_le
                (WithTop.coe_le_coe.mpr (le_top : ((6+2 : ℕ) : ℕ∞) ≤ ⊤))
            set d : Fin 8 → Site R R → Amb n := fun k => Pi.single (I k) (v k) with hd
            set r := Fin.tail (Fin.tail d) with hr
            have e1 : d = Fin.cons (d 0) (Fin.cons (d 1) r) := by
              funext k
              refine Fin.cases rfl (fun k => ?_) k
              refine Fin.cases rfl (fun k => ?_) k
              rfl
            have e2 : d ∘ σ = Fin.cons (d 1) (Fin.cons (d 0) r) := by
              funext k
              refine Fin.cases ?_ (fun k => ?_) k
              · simp [hσ, Equiv.swap_apply_left]
              refine Fin.cases ?_ (fun k => ?_) k
              · simp [hσ, Equiv.swap_apply_right]
              have h0 : k.succ.succ ≠ 0 := Fin.succ_ne_zero _
              have h1 : k.succ.succ ≠ 1 := by
                rw [← Fin.succ_zero_eq_one, Ne, Fin.succ_inj]
                exact Fin.succ_ne_zero _
              rw [Function.comp_apply, hσ, Equiv.swap_apply_of_ne_of_ne h0 h1]
              rfl
            change iteratedFDeriv ℝ 8 (normalizedExtension U) _ (d ∘ σ) =
              iteratedFDeriv ℝ 8 (normalizedExtension U) _ d
            rw [e2]
            conv_rhs => rw [e1]
            exact iteratedFDeriv_swap_head h1 _ _ _
          have hσ1 : σ 1 = i := by rw [hσ, hi, Equiv.swap_apply_right]
          have h := order_eight U hτ hτ1 hcr hU hnine h7 V V' hV hV' (I ∘ σ) (v ∘ σ)
            (fun k => hv _) 1 one_ne_zero l
            (fun k => by simp only [Function.comp_apply, hσ1]; exact hI _)
            (fun y hy => hagree y (by simpa only [Function.comp_apply, hσ1] using hy))
          rwa [hsym V hV, hsym V' hV'] at h
        · exact order_eight U hτ hτ1 hcr hU hnine h7 V V' hV hV' I v hv i hi l hI hagree
      have h9 : |a| ≤ (2048*X/τ + 128*A) * E := by
        refine h8.trans (mul_le_mul_of_nonneg_left ?_ hbig)
        rw [hE, Real.exp_le_exp]
        nlinarith
      calc |a - b| ≤ |a| + |b| := abs_sub _ _
        _ ≤ (2048*X/τ + 128*A) * E + Q * E := add_le_add h9 hQd
        _ ≤ E * (2048*X/τ + 128*A + Q + 2*Mx) := by
            nlinarith [mul_nonneg hE0.le hMx]
    · have hd' : (l:ℝ) ≤ diameter I := by exact_mod_cast (not_le.mp hd).le
      have h10 : Real.exp (-rate * diameter I) ≤ E := by
        rw [hE, Real.exp_le_exp]
        nlinarith
      calc |a - b| ≤ 2 * Mx * E :=
            hsz2.trans (mul_le_mul_of_nonneg_left h10 (by linarith))
        _ ≤ E * (2048*X/τ + 128*A + Q + 2*Mx) := by
            nlinarith [mul_nonneg hE0.le (add_nonneg hbig hQ)]

end SigmaModel.RegularAgreement
