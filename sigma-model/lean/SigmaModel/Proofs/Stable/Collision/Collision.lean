module

public import SigmaModel.Proofs.Stable.Collision.DoubleRoot
import SigmaModel.Proofs.Bg.Complex.Roots.Hurwitz
import SigmaModel.Proofs.Stable.Lines.AxisStable
import SigmaModel.Proofs.Stable.Lines.DeformationLeading
import SigmaModel.Proofs.Stable.Lines.StableAxis
import SigmaModel.Statements.Stable.Assembly

/-!
# Compactness at a rotor root collision

`RotorCollision.Stmt`, L6428–L6438. Normalize affine substitutions of the
stable deformation before taking a subsequence of both the coefficients and
the rescaled longitudinal root.
-/

public section

open Filter MvPolynomial Set Topology

namespace SigmaModel

namespace RotorCollision

noncomputable section

variable {V : Type} [Fintype V] {d : ℕ}

private theorem stable_of_coeffTendsto {p : ℕ → RotorPoly V d} {q : RotorPoly V d}
    {m : ℕ} (hp : ∀ i, (p i).totalDegree ≤ m) (hq : q.totalDegree ≤ m)
    (h : CoeffTendsto p q atTop) (hn : q ≠ 0) (hs : ∀ i, (p i).Stable) : q.Stable :=
  Bg.HurwitzTube.proof (rotorTube V d) (isOpen_rotorTube V d) _ _
    (fun i => differentiable_rotorPoly_aeval (p i)) (h.locallyUniformly hp hq)
    (Eventually.of_forall hs) (exists_rotorPoly_aeval_ne_zero hn)

omit [Fintype V] in
private theorem affine_stable {p : RotorPoly V d} (hp : p.Stable)
    (x : V × Fin (d + 1) → ℝ) {r : ℝ} (hr : 0 < r) :
    RotorPoly.Stable (affineSubstitution x r p) := by
  intro z hz
  change aeval z (affineSubstitution x r p) ≠ 0
  rw [affineSubstitution_aeval]
  apply hp
  intro i
  obtain ⟨h₀, h₁⟩ := hz i
  have him (j : V × Fin (d + 1)) :
      ((x j : ℂ) + (r : ℂ) * z j).im = r * (z j).im := by
    simp [Complex.mul_im]
  simp only [him, mul_pow, ← Finset.mul_sum]
  exact ⟨mul_pos hr h₀, mul_lt_mul_of_pos_left h₁ (pow_pos hr 2)⟩

omit [Fintype V] in
private theorem affine_ne_zero {p : RotorPoly V d} (hp : p.Stable)
    (x : V × Fin (d + 1) → ℝ) {r : ℝ} (hr : 0 < r) :
    affineSubstitution x r p ≠ 0 := by
  have he := affine_stable hp x hr (fun j => Complex.I * (rotorAxis V d j : ℂ)) (by
    intro i
    simp [rotorAxis, Fin.succ_ne_zero])
  intro h
  exact he (by simp [h])

private theorem scaledPerturbation_tendsto {s r : ℕ → ℝ} {t : ℝ}
    (hs : Tendsto s atTop (𝓝 t)) (hr : ∀ i, 1 ≤ r i) :
    Tendsto (fun i => (s i - t) / r i ^ 2) atTop (𝓝 0) := by
  have ha : Tendsto (fun i => |s i - t|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hs.sub_const t).abs
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ ha)
  intro n
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (r n))]
  exact div_le_self (abs_nonneg _) (one_le_pow₀ (hr n))

private theorem shifted_coefficients {g : SpinGraph V} {N : V → ℕ} {δ t : ℝ}
    {s r c : ℕ → ℝ} {x : ℕ → V × Fin (d + 1) → ℝ} {F : RotorPoly V d}
    (hr : ∀ i, 1 ≤ r i) (ht : Tendsto s atTop (𝓝 t)) {m : ℕ}
    (hp : ∀ i, (c i • affineSubstitution (x i) (r i)
      (g.deformation (d := d) N δ t)).totalDegree ≤ m) (hF : F.totalDegree ≤ m)
    (h : CoeffTendsto (fun i => c i • affineSubstitution (x i) (r i)
      (g.deformation N δ t)) F atTop) :
    CoeffTendsto (fun i => c i • affineSubstitution (x i) (r i)
      (g.deformation N δ (s i))) F atTop := by
  have hB := bondOp_mem g d
  have he (i : ℕ) : rotorExpNeg (((s i - t) / r i ^ 2) • g.bondOp d)
      (c i • affineSubstitution (x i) (r i) (g.deformation N δ t)) =
      c i • affineSubstitution (x i) (r i) (g.deformation N δ (s i)) := by
    rw [expNeg_smul_input ((quadratic_lowers hB).smul _),
      affineSubstitution_shift g N δ t (s i) (x i) (r i) ((zero_lt_one.trans_le (hr i)).ne')]
  have hlim := coeffTendsto_expNeg_smul hB h (scaledPerturbation_tendsto ht hr) m hp hF
  simpa only [he, zero_smul, expNeg_zero] using hlim

omit [Fintype V] in
private theorem scaled_root {p : RotorPoly V d} {x : V × Fin (d + 1) → ℝ}
    {c r u : ℝ} (hr : r ≠ 0)
    (h : aeval (fun j => (x j : ℂ) + (u : ℂ) * Complex.I * (rotorAxis V d j : ℂ)) p = 0) :
    aeval (fun j => ((u / r : ℝ) : ℂ) * Complex.I * (rotorAxis V d j : ℂ))
      (c • affineSubstitution x r p) = 0 := by
  rw [map_smul, affineSubstitution_aeval]
  have he (j : V × Fin (d + 1)) : (r : ℂ) *
      (((u / r : ℝ) : ℂ) * Complex.I * (rotorAxis V d j : ℂ)) =
      (u : ℂ) * Complex.I * (rotorAxis V d j : ℂ) := by
    rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hr]
  simp only [he, h, smul_zero]

private theorem scaled_root_limit {p : ℕ → RotorPoly V d} {F : RotorPoly V d} {m : ℕ}
    (hp : ∀ i, (p i).totalDegree ≤ m) (hm : F.totalDegree ≤ m)
    (h : CoeffTendsto p F atTop) (hF : F.Stable) {u : ℕ → ℝ} {v : ℝ}
    (hu : Tendsto u atTop (𝓝 v))
    (hroot : ∀ i, aeval (fun j => (u i : ℂ) * Complex.I * (rotorAxis V d j : ℂ)) (p i) = 0) :
    v = 0 := by
  have hz : Continuous (fun w : ℝ => fun j =>
      (w : ℂ) * Complex.I * (rotorAxis V d j : ℂ)) := by fun_prop
  have hlim := (h.locallyUniformly hp hm).tendsto_comp
    (differentiable_rotorPoly_aeval F).continuous.continuousAt ((hz.tendsto v).comp hu)
  have hzero := tendsto_nhds_unique hlim
    (show Tendsto (fun i => aeval (fun j => (u i : ℂ) * Complex.I * (rotorAxis V d j : ℂ))
      (p i)) atTop (𝓝 0) by simpa only [hroot] using tendsto_const_nhds)
  have hr := RotorStableAxis.proof d V F hF 0 ((v : ℂ) * Complex.I)
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_add, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at hr
  exact hr hzero

private theorem deformation_collision (g : SpinGraph V) (N : V → ℕ)
    (hN : ∀ i, 0 < N i) (δ t : ℝ) (hstable : (g.deformation (d := d) N δ t).Stable)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t))
    (hbad : ∀ i, ¬(g.deformation (d := d) N δ (s i)).Stable) :
    ∃ (F : RotorPoly V d) (x : ℕ → V × Fin (d + 1) → ℝ) (c : ℕ → ℝ),
      F ≠ 0 ∧ F.Stable ∧ eval 0 F = 0 ∧ eval 0 (rotorAxisDeriv d F) = 0 ∧
      CoeffTendsto (fun i => c i • (g.deformation N δ t : RotorPoly V d).translate (x i))
        F atTop := by
  let f (a : ℝ) : RotorPoly V d := g.deformation N δ a
  have hlead (a : ℝ) := RotorDeformationLeading.proof d V g N δ a hN
  have hroots (i : ℕ) : ¬(f (s i)).RealAxisRoots :=
    fun h => hbad i (RotorAxisStable.proof d V (f (s i)) N (hlead _) h)
  choose x u hpos hroot using fun i => upper_root_of_not_realAxisRoots (hroots i)
  let r (i : ℕ) := max 1 (u i)
  have hr (i : ℕ) : 1 ≤ r i := le_max_left _ _
  have hrpos (i : ℕ) : 0 < r i := zero_lt_one.trans_le (hr i)
  choose c hc hbound hnorm using fun i =>
    normalize_coefficients (affine_ne_zero hstable (x i) (hrpos i))
  let p (i : ℕ) : RotorPoly V d := c i • affineSubstitution (x i) (r i) (f t)
  let w (i : ℕ) := u i / r i
  have hw (i : ℕ) : w i ∈ Icc 0 1 :=
    ⟨div_nonneg (hpos i).le (hrpos i).le, (div_le_one (hrpos i)).mpr (le_max_right _ _)⟩
  let m := 2 * ∑ i, N i
  have hdeg (a : ℝ) (i : ℕ) :
      (c i • affineSubstitution (x i) (r i) (f a)).totalDegree ≤ m :=
    (totalDegree_smul_le _ _).trans ((affineSubstitution_degree _ _ _).trans_eq (hlead a).1)
  obtain ⟨F, v, φ, hFn, hφ, hF, hv⟩ :=
    compact_coefficients (p := p) (hdeg t) hbound hnorm hw
  have hm := hF.degree_le m (fun i => hdeg t (φ i))
  have hFs : RotorPoly.Stable (V := V) (d := d) F := by
    apply stable_of_coeffTendsto (fun i => hdeg t (φ i)) hm hF hFn
    intro i z hz
    change aeval z (c (φ i) • affineSubstitution (x (φ i)) (r (φ i)) (f t)) ≠ 0
    rw [map_smul]
    exact smul_ne_zero (hc (φ i)).ne' (affine_stable hstable _ (hrpos _) z hz)
  let q (i : ℕ) : RotorPoly V d :=
    c (φ i) • affineSubstitution (x (φ i)) (r (φ i)) (f (s (φ i)))
  have hq : CoeffTendsto q F atTop :=
    shifted_coefficients (g := g) (N := N) (δ := δ) (t := t)
      (fun i => hr (φ i)) (hs.comp hφ.tendsto_atTop) (fun i => hdeg t (φ i)) hm hF
  have hqroot (i : ℕ) : aeval (fun j => (w (φ i) : ℂ) * Complex.I * (rotorAxis V d j : ℂ))
      (q i) = 0 := scaled_root (hrpos (φ i)).ne' (hroot (φ i))
  have hv₀ : v = 0 := scaled_root_limit (fun i => hdeg (s (φ i)) (φ i)) hm hq hFs hv hqroot
  rw [hv₀] at hv
  obtain ⟨hzero, hderiv⟩ := longitudinal_double_root
    (fun i => hdeg (s (φ i)) (φ i)) hm hq hv
    (fun i => div_pos (hpos (φ i)) (hrpos (φ i))) hqroot
  have he : ∀ᶠ i in atTop, r (φ i) = 1 := by
    filter_upwards [hv.eventually (gt_mem_nhds zero_lt_one)] with i hi
    have hlu : u (φ i) < 1 := by
      by_contra! hh
      have hw₁ : w (φ i) = 1 := by
        dsimp only [w, r]
        rw [max_eq_right hh, div_self (zero_lt_one.trans_le hh).ne']
      exact (ne_of_lt hi) hw₁
    exact max_eq_left hlu.le
  refine ⟨F, x ∘ φ, c ∘ φ, hFn, hFs, hzero, hderiv, ?_⟩
  intro a
  apply (hF a).congr'
  filter_upwards [he] with i hi
  simp only [Function.comp_apply, p, f, hi, affineSubstitution_one]

end

end RotorCollision

theorem RotorCollision.proof : RotorCollision.Stmt := by
  intro d V _ g N hN δ t _ _ hs h
  have hf : ∃ᶠ s in 𝓝[Icc (0 : ℝ) 1] t,
      ¬(g.deformation (d := d) N δ s).Stable := by
    simpa only [Filter.Frequently, not_not] using h
  obtain ⟨s, hs', hbad⟩ := exists_seq_forall_of_frequently hf
  exact RotorCollision.deformation_collision g N hN δ t hs (hs'.mono_right nhdsWithin_le_nhds) hbad

end SigmaModel
