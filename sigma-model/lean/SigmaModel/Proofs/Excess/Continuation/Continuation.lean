module

public import SigmaModel.Statements.Excess.Continuation
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # CountContinuation

L7163–L7191 and L7199–L7202. At fixed width ratio, Cauchy's estimate controls
rounding on the slit. Compactness of the slit makes the upper bound uniform,
so a single sufficiently large temperature gives the holomorphic witness.
-/

public section

open Complex Filter Set Topology

namespace SigmaModel

private theorem countConvergesAt_tendsto {α : Type*} {F : Filter α} {β : α → ℝ}
    {U : Filter ℝ} {h : ℝ → ℕ} {g : ℝ → ℝ → ℕ → ℝ} {X Y v : ℝ}
    {t : α → ℝ} {w : α → ℕ} (hg : CountConvergesAt U h g X Y v)
    (hβ : Tendsto β F U) (hlegal : ∀ᶠ i in F, 2 ≤ t i ∧ 3 ≤ w i)
    (ht : Tendsto (fun i => t i / h (β i)) F (𝓝 X))
    (hw : Tendsto (fun i => (w i : ℝ) / h (β i)) F (𝓝 Y)) :
    Tendsto (fun i => g (β i) (t i) (w i)) F (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hev⟩ := hg ε hε
  filter_upwards [hβ.eventually hev, hlegal, (Metric.tendsto_nhds.mp ht) δ hδ,
    (Metric.tendsto_nhds.mp hw) δ hδ] with i hi hl hti hwi
  simpa only [Real.dist_eq] using hi (t i) (w i) hl.1 hl.2
    (by simpa only [Real.dist_eq] using hti) (by simpa only [Real.dist_eq] using hwi)

private theorem eventually_on_compact {α X : Type*} [TopologicalSpace X] {F : Filter α}
    {S : Set X} (hS : IsCompact S) {p : α → X → Prop}
    (hp : ∀ x ∈ S, ∀ᶠ i in F ×ˢ 𝓝 x, p i.1 i.2) :
    ∀ᶠ i in F, ∀ x ∈ S, p i x := by
  classical
  choose a ha b hb hab using fun x hx => eventually_prod_iff.mp (hp x hx)
  obtain ⟨J, hJ⟩ := hS.elim_nhds_subcover' (fun x hx => {y | b x hx y}) hb
  filter_upwards [(eventually_all_finset J).2 (fun j _ => ha j j.2)] with i hi x hx
  obtain ⟨j, hj, hbjx⟩ := mem_iUnion₂.mp (hJ hx)
  exact hab j j.2 (hi j hj) hbjx

private theorem continuation_cauchy {f : ℂ → ℂ} {M : ℝ}
    (hf : DifferentiableOn ℂ f {z | (1 : ℝ) / 56 < z.re})
    (hM : ∀ z : ℂ, (1 : ℝ) / 56 < z.re → ‖f z‖ ≤ M)
    {z z' : ℂ} (hz : (1 : ℝ) / 40 ≤ z.re) (hz' : (1 : ℝ) / 40 ≤ z'.re) :
    ‖f z' - f z‖ ≤ (M / (1 / 224)) * ‖z' - z‖ := by
  let D : Set ℂ := {w | (1 : ℝ) / 56 < w.re}
  have ho : IsOpen D := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {w : ℂ | (1 : ℝ) / 40 ≤ w.re} :=
    (convex_Ici _).linear_preimage Complex.reCLM.toLinearMap
  refine hconv.norm_image_sub_le_of_norm_deriv_le ?_ ?_ hz hz'
  · intro w hw
    change (1 : ℝ) / 40 ≤ w.re at hw
    exact hf.differentiableAt (ho.mem_nhds (show w ∈ D from
      lt_of_lt_of_le (by norm_num : (1 : ℝ) / 56 < 1 / 40) hw))
  · intro w hw
    have hball : Metric.closedBall w (1 / 224) ⊆ D := by
      intro v hv
      have hd : ‖v - w‖ ≤ 1 / 224 := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hv
      have hre := neg_abs_le (v - w).re
      rw [Complex.sub_re] at hre
      change (1 : ℝ) / 40 ≤ w.re at hw
      change (1 : ℝ) / 56 < v.re
      have ha := Complex.abs_re_le_norm (v - w)
      rw [Complex.sub_re] at ha
      linarith
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
    · exact (hf.mono (Metric.closure_ball_subset_closedBall.trans hball)).diffContOnCl
    · exact fun v hv => hM v (hball (Metric.sphere_subset_closedBall hv))

private theorem scaled_nat_tendsto {α : Type*} {F : Filter α} {h : α → ℕ}
    (hh : Tendsto h F atTop) (q : ℕ) :
    Tendsto (fun i => ((q * h i : ℕ) : ℝ) / h i) F (𝓝 (q : ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hh.eventually_ge_atTop 1] with i hi
  have hp : (h i : ℝ) ≠ 0 := by exact_mod_cast (by omega : h i ≠ 0)
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ hp]

private theorem eventually_legal_time {α : Type*} {F : Filter α} {h t : α → ℕ} {X : ℝ}
    (hh : Tendsto h F atTop) (hX : 0 < X)
    (ht : Tendsto (fun i => (t i : ℝ) / h i) F (𝓝 X)) :
    ∀ᶠ i in F, 3 ≤ t i := by
  have hr : Tendsto (fun i => (h i : ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp hh
  filter_upwards [hr.eventually_ge_atTop (max 1 (3 / (X / 2))),
    ht.eventually_const_lt (show X / 2 < X by linarith)] with i hi hti
  have hp : 0 < (h i : ℝ) := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hi)
  have h₁ := (lt_div_iff₀ hp).mp hti
  have h₂ := (div_le_iff₀ (half_pos hX)).mp ((le_max_right _ _).trans hi)
  exact_mod_cast (show (3 : ℝ) ≤ t i by linarith)

private theorem rounded_time_tendsto {α : Type*} {F : Filter α} {h : α → ℕ}
    {r : α → ℝ} {R : ℝ} (hh : Tendsto h F atTop) (hR : 0 < R)
    (hr : Tendsto r F (𝓝 R)) :
    Tendsto (fun i => (⌈r i * h i⌉₊ : ℝ) / h i) F (𝓝 R) := by
  have hinv : Tendsto (fun i => (h i : ℝ)⁻¹) F (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hh)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hr (by simpa using hr.add hinv) ?_ ?_
  · filter_upwards [hh.eventually_ge_atTop 1] with i hi
    have hp : 0 < (h i : ℝ) := by exact_mod_cast (by omega : 0 < h i)
    exact (le_div_iff₀ hp).mpr (Nat.le_ceil _)
  · filter_upwards [hh.eventually_ge_atTop 1, hr.eventually_const_lt hR] with i hi hri
    have hp : 0 < (h i : ℝ) := by exact_mod_cast (by omega : 0 < h i)
    apply (div_le_iff₀ hp).mpr
    calc
      (⌈r i * h i⌉₊ : ℝ) ≤ r i * h i + 1 :=
        (Nat.ceil_lt_add_one (mul_nonneg hri.le hp.le)).le
      _ = (r i + (h i : ℝ)⁻¹) * h i := by rw [add_mul, inv_mul_cancel₀ hp.ne']

private theorem continuation_half_plane {U : Filter ℝ} {h : ℝ → ℕ}
    {s : ℝ → ℝ → ℕ → ℝ} {f : ℝ → ℂ → ℂ} {b q : ℕ} {r V B : ℝ}
    (hh : Tendsto h U atTop) (hb : 0 < b) (hq : 0 < (q : ℝ) * r) (hB : V < B)
    (hlog : CountConvergesAt U h (fun β t w => Real.log (1 + s β t w))
      ((q : ℝ) * r) (↑(b * q) : ℝ) V)
    (hanti : ∀ᶠ β in U, ∀ w ≥ 3, AntitoneOn (fun t => s β t w) (Ici 2))
    (hf : ∀ᶠ β in U, ∀ z : ℂ, 2 < z.re → ‖f β z‖ ≤ 1 + s β z.re (b * q * h β)) :
    ∀ᶠ β in U, ∀ z : ℂ, r < z.re → ‖f β ((↑(q * h β) : ℂ) * z)‖ ≤ Real.exp B := by
  let t : ℝ → ℝ := fun β => (q : ℝ) * r * h β
  have ht : Tendsto t U atTop :=
    Tendsto.const_mul_atTop hq (tendsto_natCast_atTop_atTop.comp hh)
  have htn : Tendsto (fun β => t β / h β) U (𝓝 ((q : ℝ) * r)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hh.eventually_ge_atTop 1] with β hβ
    have hp : (h β : ℝ) ≠ 0 := by exact_mod_cast (by omega : h β ≠ 0)
    exact (mul_div_cancel_right₀ _ hp).symm
  have hwn := scaled_nat_tendsto hh (b * q)
  have hq' : q ≠ 0 := by intro he; simp [he] at hq
  have hwp : 0 < ((b * q : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hb (Nat.pos_of_ne_zero hq')
  have hw := eventually_legal_time hh hwp hwn
  have ht2 := ht.eventually_ge_atTop 2
  have hlim := countConvergesAt_tendsto hlog tendsto_id (ht2.and hw) htn hwn
  filter_upwards [hf, hanti, ht2, hw, hh.eventually_ge_atTop 1,
    hlim.eventually_lt_const hB] with β hfβ haβ htβ hwβ hhβ hlβ z hz
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq'
  have hhpos : 0 < (h β : ℝ) := by exact_mod_cast (by omega : 0 < h β)
  have htime : t β < ((↑(q * h β) : ℂ) * z).re := by
    simp only [Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul]
    dsimp [t]
    nlinarith [mul_pos (mul_pos hqpos hhpos) (sub_pos.mpr hz)]
  have hbnd := (hfβ _ (htβ.trans_lt htime)).trans
    (add_le_add_right (haβ _ hwβ htβ (htβ.trans htime.le) htime.le) 1)
  by_cases hs : 0 < 1 + s β (t β) (b * q * h β)
  · exact hbnd.trans ((Real.exp_log hs).symm.le.trans (Real.exp_le_exp.mpr hlβ.le))
  · exact hbnd.trans ((not_lt.mp hs).trans (Real.exp_pos _).le)

private theorem continuation_scaled_holomorphic {h q : ℕ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z | 2 < z.re}) (hh : (112 : ℝ) < q * (h : ℝ)) :
    DifferentiableOn ℂ (fun z => f ((↑(q * h) : ℂ) * z)) {z | (1 : ℝ) / 56 < z.re} := by
  refine hf.comp (differentiable_id.const_mul _).differentiableOn ?_
  intro z hz
  change (1 : ℝ) / 56 < z.re at hz
  change 2 < ((↑(q * h) : ℂ) * z).re
  simp only [Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul]
  nlinarith [mul_pos (show 0 < (q : ℝ) * h by linarith)
    (show 0 < z.re - 1 / 56 by linarith)]

private theorem continuation_slit {U : Filter ℝ} {h : ℝ → ℕ}
    {g : ℝ → ℝ → ℕ → ℝ} {a : ℝ → ℕ → ℝ} {f : ℝ → ℂ → ℂ} {b q : ℕ}
    {A B M : ℝ} {G₀ : ℝ → ℝ} (hh : Tendsto h U atTop) (hb : 0 < b) (hq : 0 < q)
    (ha : Tendsto (fun β => (h β : ℝ) * a β (b * q * h β)) U (𝓝 A))
    (hg : ∀ x ∈ Icc (1 / 28 : ℝ) (1 / 2),
      CountConvergesAt U h g q (x * ↑(b * q)) (G₀ x))
    (hB : ∀ x ∈ Icc (1 / 28 : ℝ) (1 / 2), G₀ x - (q : ℝ) * x * A < B)
    (hf : ∀ᶠ β in U, ∀ t : ℕ, 3 ≤ t →
      ‖f β t‖ ≤ Real.exp (g β (↑(q * h β)) (b * t) - t * a β (b * q * h β)))
    (hM : ∀ᶠ β in U,
      DifferentiableOn ℂ (fun z => f β ((↑(q * h β) : ℂ) * z)) {z | 1 / 56 < z.re} ∧
      ∀ z : ℂ, 1 / 56 < z.re → ‖f β ((↑(q * h β) : ℂ) * z)‖ ≤ M) :
    ∀ᶠ β in U, ∀ x ∈ Icc (1 / 28 : ℝ) (1 / 2),
      ‖f β ((↑(q * h β) : ℂ) * (x : ℂ))‖ ≤ Real.exp B := by
  apply eventually_on_compact isCompact_Icc
  intro x hx
  let F := U ×ˢ 𝓝 x
  let t : ℝ × ℝ → ℕ := fun i => ⌈((q : ℝ) * i.2) * h i.1⌉₊
  let mesh : ℝ × ℝ → ℝ := fun i => (t i : ℝ) / (↑(q * h i.1) : ℝ)
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hx' : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  have hhr : Tendsto (fun i : ℝ × ℝ => h i.1) F atTop := hh.comp tendsto_fst
  have hsnd : Tendsto (Prod.snd : ℝ × ℝ → ℝ) F (𝓝 x) := tendsto_snd
  have ht : Tendsto (fun i => (t i : ℝ) / h i.1) F (𝓝 ((q : ℝ) * x)) :=
    rounded_time_tendsto hhr (mul_pos hq' hx') (hsnd.const_mul (q : ℝ))
  have ht3 := eventually_legal_time hhr (mul_pos hq' hx') ht
  have hw : Tendsto (fun i : ℝ × ℝ => (↑(b * t i) : ℝ) / h i.1) F
      (𝓝 (x * ↑(b * q))) := by
    simpa only [Nat.cast_mul, mul_div_assoc, show (b : ℝ) * (q * x) = x * (b * q) by ring]
      using ht.const_mul (b : ℝ)
  have hw3 := eventually_legal_time hhr (by positivity) hw
  have hy := scaled_nat_tendsto hhr q
  have hy2 : ∀ᶠ i : ℝ × ℝ in F, (2 : ℝ) ≤ (↑(q * h i.1) : ℝ) :=
    (eventually_legal_time hhr hq' hy).mono fun i hi =>
      by exact_mod_cast (by omega : 2 ≤ q * h i.1)
  have hG := countConvergesAt_tendsto (hg x hx) tendsto_fst (hy2.and hw3) hy hw
  have hrate : Tendsto (fun i : ℝ × ℝ => (t i : ℝ) * a i.1 (b * q * h i.1)) F
      (𝓝 ((q : ℝ) * x * A)) := by
    refine (ht.mul (ha.comp tendsto_fst)).congr' ?_
    filter_upwards [hhr.eventually_ge_atTop 1] with i hi
    have hn : (h i.1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : h i.1 ≠ 0)
    change (t i : ℝ) / h i.1 * ((h i.1 : ℝ) * a i.1 (b * q * h i.1)) = _
    rw [← mul_assoc, div_mul_cancel₀ _ hn]
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp (hG.sub hrate)
  have hm : Tendsto mesh F (𝓝 x) := by
    convert ht.div_const (q : ℝ) using 1
    · funext i
      simp only [mesh, Nat.cast_mul, div_div]
      rw [mul_comm (q : ℝ)]
    · rw [mul_comm (q : ℝ), mul_div_cancel_right₀ _ hq'.ne']
  have hd := ((Complex.continuous_ofReal.continuousAt.tendsto.comp hm).sub
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hsnd)).norm
  have hdist : Tendsto (fun i : ℝ × ℝ =>
      (M / (1 / 224)) * ‖(mesh i : ℂ) - (i.2 : ℂ)‖) F (𝓝 0) := by
    simpa using hd.const_mul (M / (1 / 224))
  have hupper := (hexp.add hdist).eventually_lt_const
    (show Real.exp (G₀ x - (q : ℝ) * x * A) + 0 < Real.exp B by
      simpa using Real.exp_lt_exp.mpr (hB x hx))
  have hx₀ : 1 / 40 < x := lt_of_lt_of_le (by norm_num) hx.1
  filter_upwards [tendsto_fst.eventually hf, tendsto_fst.eventually hM, ht3, hupper,
    hsnd.eventually_const_lt hx₀, hm.eventually_const_lt hx₀, hhr.eventually_ge_atTop 1]
    with i hfi hMi hti hu hi hm' hh'
  have hmesh : (↑(q * h i.1) : ℂ) * (mesh i : ℂ) = (t i : ℂ) := by
    have hn : (↑(q * h i.1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos hq (by omega : 0 < h i.1)).ne'
    rw [← ofReal_natCast (q * h i.1), ← ofReal_mul]
    change ((↑(q * h i.1) * ((t i : ℝ) / ↑(q * h i.1)) : ℝ) : ℂ) = _
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hn, ofReal_natCast]
  have hc := continuation_cauchy hMi.1 hMi.2
    (z := (i.2 : ℂ)) (z' := (mesh i : ℂ)) (by simpa using hi.le) (by simpa using hm'.le)
  rw [hmesh] at hc
  exact (norm_le_norm_add_norm_sub _ _).trans
    ((add_le_add (hfi _ hti) (by simpa only [norm_sub_rev] using hc)).trans hu.le)

private theorem countResidual_symm {U : Filter ℝ} {h : ℝ → ℕ} {g : ℝ → ℝ → ℕ → ℝ}
    {s₀ C : ℝ} {G : ℝ → ℝ → ℝ} (hG : CountLimit U h g s₀ C G)
    {X Y : ℝ} (hX : s₀ < X) (hY : s₀ < Y) :
    countResidual s₀ G X Y = countResidual s₀ G Y X := by
  unfold countResidual
  rw [(hG.1 X hX Y hY).2.1]
  ring

private theorem continuation_width {U : Filter ℝ} {h : ℝ → ℕ} {g : ℝ → ℝ → ℕ → ℝ}
    {s₀ C : ℝ} {G : ℝ → ℝ → ℝ} {k : ℕ} {η : ℝ}
    (hs₀ : 0 < s₀) (hk : 2 * s₀ < (k : ℝ) / 4) (hη : 0 < η)
    (hG : CountLimit U h g s₀ C G) (hshape : CountLimitShape s₀ C G) :
    let u := countSlope s₀ G
    let R := countResidual s₀ G
    ∃ m : ℕ, 1 ≤ m ∧
      let Y : ℝ := (625 * m * (7 * k) : ℕ)
      s₀ < Y / 28 ∧
      countRemainder s₀ G ((k : ℝ) / 4) Y < Y * (u ((k : ℝ) / 4) + η) ∧
      (∀ x ∈ Icc (1 / 28 : ℝ) (1 / 2), R (7 * k) (x * Y) < Y * (u (7 * k) / 2 + η)) ∧
      Y * (24 / 25 * u (25 * k) - η) < R (25 * k) (24 * Y / 25) - 24 * k * u Y := by
  dsimp only
  let u := countSlope s₀ G
  let R := countResidual s₀ G
  rcases hshape with ⟨_, _, _, hu, hshape⟩
  have hk₀ : 0 < (k : ℝ) := by linarith
  have hquarter : s₀ < (k : ℝ) / 4 := by linarith
  have hseven : s₀ < 7 * (k : ℝ) := by linarith
  have htwentyfive : s₀ < 25 * (k : ℝ) := by linarith
  obtain ⟨D, hD⟩ := eventually_atTop.mp
    ((hshape _ hseven).2.2.1.eventually_lt_const (lt_add_of_pos_right _ hη))
  have hhalf := (hshape _ hquarter).2.2.1.eventually_lt_const (lt_add_of_pos_right _ hη)
  have hsmall : ∀ᶠ Y : ℝ in atTop, 24 * (k : ℝ) * (u Y / Y) < η := by
    apply (hu.const_mul (24 * (k : ℝ))).eventually_lt_const
    simpa using hη
  have hwidth : Tendsto (fun m : ℕ => ((625 * m * (7 * k) : ℕ) : ℝ)) atTop atTop := by
    have hfactor : 0 < 4375 * (k : ℝ) := by positivity
    simpa only [Nat.cast_mul, Nat.cast_ofNat,
      show ∀ m : ℝ, 4375 * (k : ℝ) * m = 625 * m * (7 * k) by intro m; ring]
      using Tendsto.const_mul_atTop hfactor (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨m, hm, hlarge, hhalf', hsmall'⟩ := ((eventually_ge_atTop 1).and
    ((hwidth.eventually_ge_atTop (28 * (max s₀ D + 1))).and
      ((hwidth.eventually hhalf).and (hwidth.eventually hsmall)))).exists
  let Y : ℝ := (625 * m * (7 * k) : ℕ)
  have hY₀ : s₀ < Y / 28 := by linarith [le_max_left s₀ D]
  have hDY : D ≤ Y / 28 := by linarith [le_max_right s₀ D]
  have hY : 0 < Y := by linarith
  have hYs : s₀ < Y := by linarith
  refine ⟨m, hm, hY₀, ?_, ?_, ?_⟩
  · rw [countRemainder, countResidual_symm hG hquarter hYs]
    have hb := (div_lt_iff₀ hY).mp hhalf'
    have hp := mul_nonneg (by linarith : 0 ≤ (k : ℝ) / 4) (hshape Y hYs).1
    linarith
  · intro x hx
    have hxY : Y / 28 ≤ x * Y := by
      simpa only [div_mul_eq_mul_div, one_mul] using mul_le_mul_of_nonneg_right hx.1 hY.le
    have hxs : s₀ < x * Y := hY₀.trans_le hxY
    rw [countResidual_symm hG hseven hxs]
    have hlocal := (div_lt_iff₀ (hs₀.trans hxs)).mp (hD (x * Y) (hDY.trans hxY))
    have hu₀ : 0 ≤ u (7 * k) + η := add_nonneg (hshape _ hseven).1 hη.le
    calc
      R (x * Y) (7 * k) < (u (7 * k) + η) * (x * Y) := hlocal
      _ ≤ (u (7 * k) + η) * ((1 / 2) * Y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx.2 hY.le) hu₀
      _ ≤ Y * (u (7 * k) / 2 + η) := by nlinarith [mul_nonneg hY.le hη.le]
  · have hy : s₀ < 24 * Y / 25 := by linarith
    rw [countResidual_symm hG htwentyfive hy]
    have hv := (hshape _ htwentyfive).2.2.2.2 _ hy
    change 0 ≤ R (24 * Y / 25) (25 * k) - (24 * Y / 25) * u (25 * k) at hv
    have he : 24 * (k : ℝ) * u Y < η * Y := by
      apply (div_lt_iff₀ hY).mp
      rwa [mul_div_assoc]
    change Y * (24 / 25 * u (25 * k) - η) < R (24 * Y / 25) (25 * k) - 24 * k * u Y
    linarith

theorem CountContinuation.proof : CountContinuation.Stmt := by
  intro U hU h g s a s₀ C G k hs₀ hk hh hG hshape hnorm hanti hfam η hη
  let u := countSlope s₀ G
  let p := countArea s₀ G
  let q : ℕ := 7 * k
  obtain ⟨m, hm, hY₀, hhalf, hslit, hanchor⟩ := continuation_width hs₀ hk hη hG hshape
  let b : ℕ := 625 * m
  let Y : ℝ := (↑(b * q) : ℝ)
  have hb : 0 < b := by dsimp [b]; omega
  have hk₀ : 0 < (k : ℝ) := by linarith
  have hq' : (q : ℝ) = 7 * (k : ℝ) := by simp [q]
  have hqpos : 0 < (q : ℝ) := by rw [hq']; positivity
  have hq : 0 < q := by exact_mod_cast hqpos
  have hq56 : (q : ℝ) * (1 / 56) = (k : ℝ) / 8 := by rw [hq']; ring
  have hq28 : (q : ℝ) * (1 / 28) = (k : ℝ) / 4 := by rw [hq']; ring
  have h8 : s₀ < (k : ℝ) / 8 := by linarith
  have h4 : s₀ < (k : ℝ) / 4 := by linarith
  have hY : s₀ < Y := by change s₀ < Y / 28 at hY₀; linarith
  have hq₀ : s₀ < (q : ℝ) := by rw [hq']; linarith
  have heq : 4375 * m * k = b * q := by dsimp [b, q]; ring
  obtain ⟨f, hf, hfanchor⟩ := hfam m hm
  dsimp only at hf hfanchor
  rw [heq] at hf hfanchor
  have hhU : Tendsto h (U : Filter ℝ) atTop := hh.mono_left hU
  have hlog8 := (hnorm _ h8 _ hY).2
  have hlog4 := (hnorm _ h4 _ hY).2
  rw [← hq56] at hlog8
  rw [← hq28] at hlog4
  let M := Real.exp (countRemainder s₀ G ((q : ℝ) * (1 / 56)) Y + 1)
  have hf8 := continuation_half_plane hhU hb (hs₀.trans (hq56 ▸ h8))
    (lt_add_of_pos_right _ zero_lt_one) hlog8 hanti (hf.mono fun _ hβ => hβ.2.1)
  have hf4 := continuation_half_plane hhU hb (hs₀.trans (hq28 ▸ h4))
    (show countRemainder s₀ G ((q : ℝ) * (1 / 28)) Y < Y * (u ((k : ℝ) / 4) + η) by
      rw [hq28]
      exact hhalf) hlog4 hanti (hf.mono fun _ hβ => hβ.2.1)
  have hscale : Tendsto (fun β => (q : ℝ) * h β) (U : Filter ℝ) atTop :=
    Tendsto.const_mul_atTop hqpos (tendsto_natCast_atTop_atTop.comp hhU)
  have hwide : ∀ᶠ β in (U : Filter ℝ),
      DifferentiableOn ℂ (fun z => f β ((↑(q * h β) : ℂ) * z)) {z | 1 / 56 < z.re} ∧
      ∀ z : ℂ, 1 / 56 < z.re → ‖f β ((↑(q * h β) : ℂ) * z)‖ ≤ M := by
    filter_upwards [hf, hf8, hscale.eventually_gt_atTop 112] with β hfβ hmβ hscaleβ
    exact ⟨continuation_scaled_holomorphic hfβ.1 hscaleβ, hmβ⟩
  have hrate : Tendsto (fun β => (h β : ℝ) * a β (b * q * h β)) (U : Filter ℝ)
      (𝓝 (p * Y + u Y)) := by
    have ht := scaled_nat_tendsto hhU q
    have hw := scaled_nat_tendsto hhU (b * q)
    have ht3 := eventually_legal_time hhU hqpos ht
    have hw3 := eventually_legal_time hhU (show 0 < Y by linarith) hw
    have ht2 : ∀ᶠ β in (U : Filter ℝ), (2 : ℝ) ≤ (↑(q * h β) : ℝ) :=
      ht3.mono (fun β hβ => by exact_mod_cast (by omega : 2 ≤ q * h β))
    exact countConvergesAt_tendsto (hnorm _ hq₀ _ hY).1 tendsto_id (ht2.and hw3) ht hw
  have hexcess : ∀ x ∈ Icc (1 / 28 : ℝ) (1 / 2),
      CountConvergesAt (U : Filter ℝ) h g q (x * Y) (G q (x * Y)) := by
    intro x hx
    have hxy : Y / 28 ≤ x * Y := by
      simpa only [div_mul_eq_mul_div, one_mul] using
        mul_le_mul_of_nonneg_right hx.1 (show 0 ≤ Y by linarith)
    exact (hG.1 _ hq₀ _ (hY₀.trans_le hxy)).1
  have hbudget : ∀ x ∈ Icc (1 / 28 : ℝ) (1 / 2),
      G q (x * Y) - (q : ℝ) * x * (p * Y + u Y) < Y * (u (7 * k) / 2 + η) := by
    intro x hx
    have hx₀ : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    have hu : 0 ≤ u Y := (hshape.2.2.2.2 Y hY).1
    have hp : 0 ≤ (q : ℝ) * x * u Y := by positivity
    calc
      G q (x * Y) - (q : ℝ) * x * (p * Y + u Y) ≤ countResidual s₀ G q (x * Y) := by
        change _ ≤ G q (x * Y) - p * q * (x * Y)
        nlinarith
      _ < Y * (u (7 * k) / 2 + η) := by simpa only [hq'] using hslit x hx
  have hslit' := continuation_slit hhU hb hq hrate hexcess hbudget
    (hf.mono fun _ hβ => hβ.2.2) hwide
  have hval := hfanchor.eventually_const_lt (Real.exp_lt_exp.mpr hanchor)
  obtain ⟨β, hwβ, hupper, hslitβ, hvalβ⟩ := (hwide.and (hf4.and (hslit'.and hval))).exists
  refine ⟨Y, fun z => f β ((↑(q * h β) : ℂ) * z), by linarith,
    hwβ.1.mono (fun _ hz => lt_trans (by norm_num : (1 : ℝ) / 56 < 1 / 28) hz), hupper,
    fun x hx hx' => hslitβ x ⟨hx.le, hx'⟩, ?_⟩
  have heval : (↑(q * h β) : ℂ) * (24 / 7) = (↑(24 * k * h β) : ℂ) := by
    push_cast [q]
    ring
  simpa only [heval] using hvalβ.le

end SigmaModel
