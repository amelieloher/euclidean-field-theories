module

public import YMFlow.M3.Proofs.Retained.TorM
public import YMFlow.Lib.Ward.RV3

/-!
# x.retained, stage D15: the derivatives of `F₁` along a coarse line

`line1`, `line2`: the first and second derivatives of `F₁` along `B₀ = sA` are the contractions of the vertices of `W₁ - log J` with `y`, `z`
and the traces of the propagator with the vertices of the action.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology Matrix
open YMFlow.Lib.Laplace YMFlow.Lib.Haar
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Ward hiding Lg_near
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

open Cr VX

section Gen

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ}

theorem d1_half (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) (v : X) :
    fderiv ℝ (fun x => f x + g x / 2) 0 v = fderiv ℝ f 0 v + fderiv ℝ g 0 v / 2 := by
  have h := (hf.differentiableAt (by norm_num)).hasFDerivAt.add ((hg.differentiableAt (by norm_num)).hasFDerivAt.mul_const (2 : ℝ)⁻¹)
  have e : (fun x => f x + g x / 2) = f + fun x => g x * (2 : ℝ)⁻¹ := funext fun x => by rw [Pi.add_apply, div_eq_mul_inv]
  rw [e, h.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring

theorem d2_half (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) (v w : X) :
    D2 (fun x => f x + g x / 2) 0 v w = D2 f 0 v w + D2 g 0 v w / 2 := by
  have e : fderiv ℝ (fun x => f x + g x / 2) =ᶠ[𝓝 0] fun x => fderiv ℝ f x + (2 : ℝ)⁻¹ • fderiv ℝ g x := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with x h1 h2
    have h := (h1.differentiableAt (by norm_num)).hasFDerivAt.add ((h2.differentiableAt (by norm_num)).hasFDerivAt.mul_const (2 : ℝ)⁻¹)
    have e : (fun x => f x + g x / 2) = f + fun x => g x * (2 : ℝ)⁻¹ := funext fun x => by rw [Pi.add_apply, div_eq_mul_inv]
    rw [e, h.fderiv]
  have h := ((sm_df (n := 0) (sm_fd hf)).hasFDerivAt).add ((sm_df (n := 0) (sm_fd hg)).hasFDerivAt.const_smul (2 : ℝ)⁻¹)
  unfold D2
  rw [e.fderiv_eq]
  refine (congrArg (fun L : X →L[ℝ] X →L[ℝ] ℝ => L v w) h.fderiv).trans ?_
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring

/-- The coefficients of a double sum of products. -/
theorem tT_dsum {ι : Type} [Fintype ι] {f g : ι → ι → ℝ → ℝ} (hf : ∀ i j, C2 (f i j)) (hg : ∀ i j, C2 (g i j)) :
    C2 (fun s => ∑ i, ∑ j, f i j s * g i j s) ∧ tT (fun s => ∑ i, ∑ j, f i j s * g i j s) = ∑ i, ∑ j, tT (f i j) * tT (g i j) := by
  have h1 : ∀ i, C2 fun s => ∑ j, f i j s * g i j s := fun i => C2.sum' fun j => (hf i j).mul (hg i j)
  refine ⟨C2.sum' h1, ?_⟩
  rw [tT_sum _ _ h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tT_sum _ _ fun j => (hf i j).mul (hg i j)]
  exact Finset.sum_congr rfl fun j _ => tT_mul (hf i j) (hg i j)

theorem tT_sum1 {ι : Type} [Fintype ι] {f g : ι → ℝ → ℝ} (hf : ∀ i, C2 (f i)) (hg : ∀ i, C2 (g i)) :
    C2 (fun s => ∑ i, f i s * g i s) ∧ tT (fun s => ∑ i, f i s * g i s) = ∑ i, tT (f i) * tT (g i) := by
  refine ⟨C2.sum' fun i => (hf i).mul (hg i), ?_⟩
  rw [tT_sum _ _ fun j => (hf j).mul (hg j)]
  exact Finset.sum_congr rfl fun j _ => tT_mul (hf j) (hg j)

theorem tT_half {f g : ℝ → ℝ} (hf : C2 f) (hg : C2 g) : tT (fun s => f s + g s / 2) = tT f + (1 / 2 : ℝ) • tT g := by
  have e : (fun s => f s + g s / 2) = fun s => f s + g s * (1 / 2 : ℝ) := funext fun s => by ring
  rw [e, tT_add hf (hg.mul contDiffAt_const), tT_mul_const hg, mul_comm, smul_one_mul_T3]

end Gen

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {Lc : ℕ+} {H : HaarChart N} {K : Construction N ε} {W : Fin 3 → LocalAction N c Cj}
  {θ : ContDiffBump (0 : Lie N)} {cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)}
  {R Kc : Set (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))} {r₀ r₁ ρ₀ lam ρ : ℝ}

section Point

variable {y₀ : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)} {B₀ : Field (Torus Lc) (Lie N)}
  (S : LapSetup (phiT K (W 0) Lc θ) cc (ampT H K W Lc θ) R Kc r₀ r₁ ρ₀ lam) (C : ChT K W θ cc y₀ B₀) (O : LgOk N ρ)
  (hB : ∀ f, ‖B₀ f‖ < ρ) (hy : ∀ e, ‖extL K.b (K.fineSide Lc) y₀ e‖ < ρ) (hr1 : ‖B₀‖ < r₁)

include S C O hB hy hr1

/-- The one-loop function in the labels. -/
theorem MT_nM : 0 < (nM (eF K Lc) (Phs K (W 0) y₀ B₀) 0).det ∧ ContDiffAt ℝ 2 (fun x : XT K Lc => oneD H K (W 1) y₀ x.1) 0 ∧
    ContDiffAt ℝ 2 (fun x => Real.log (nM (eF K Lc) (Phs K (W 0) y₀ B₀) x).det) 0 ∧
    MT H K W y₀ B₀ =ᶠ[𝓝 0] fun x => oneD H K (W 1) y₀ x.1 + Real.log (nM (eF K Lc) (Phs K (W 0) y₀ B₀) x).det / 2 := by
  have hΨ : ContDiffAt ℝ (4 : ℕ) (Phs K (W 0) y₀ B₀) 0 := sm_le C.smΨ (by norm_num)
  have h0 : 0 < (nM (eF K Lc) (Phs K (W 0) y₀ B₀) 0).det := by
    rw [← frM_nM (sm_le C.smΨ (by norm_num))]; exact frM_det_pos S C O hB hr1
  refine ⟨h0, ?_, (YMFlow.Lib.Taylor.contDiffAt_det (nM_sm hΨ)).log h0.ne', ?_⟩
  · exact ContDiffAt.comp (g := oneD H K (W 1) y₀) (f := Prod.fst) (0 : XT K Lc) (oneD_sm O hy) contDiffAt_fst
  · filter_upwards [hΨ.eventually (by simp)] with x hx
    show _ + Real.log (frM _ x).det / 2 = _
    rw [frM_nM (sm_le hx (by norm_num))]

/-- The first derivative of the one-loop function. -/
theorem MT_d1 (v : XT K Lc) : fderiv ℝ (MT H K W y₀ B₀) 0 v = fderiv ℝ (fun x : XT K Lc => oneD H K (W 1) y₀ x.1) 0 v +
    (∑ i, ∑ j, (nM (eF K Lc) (Phs K (W 0) y₀ B₀) 0)⁻¹ i j * D3 (Phs K (W 0) y₀ B₀) 0 v (eF K Lc i) (eF K Lc j)) / 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := MT_nM (H := H) S C O hB hy hr1
  rw [h3.fderiv_eq, d1_half h1 h2, ldF1 (sm_le C.smΨ (by norm_num)) h0]

/-- The second derivative of the one-loop function. -/
theorem MT_d2 (v w : XT K Lc) : D2 (MT H K W y₀ B₀) 0 v w = D2 (fun x : XT K Lc => oneD H K (W 1) y₀ x.1) 0 v w +
    (∑ i, ∑ j, (nM (eF K Lc) (Phs K (W 0) y₀ B₀) 0)⁻¹ i j * D4 (Phs K (W 0) y₀ B₀) 0 v w (eF K Lc i) (eF K Lc j) -
      ∑ i, ∑ j, (∑ k, (nM (eF K Lc) (Phs K (W 0) y₀ B₀) 0)⁻¹ i k * D3 (Phs K (W 0) y₀ B₀) 0 v (eF K Lc j) (eF K Lc k)) *
        ∑ k, (nM (eF K Lc) (Phs K (W 0) y₀ B₀) 0)⁻¹ j k * D3 (Phs K (W 0) y₀ B₀) 0 w (eF K Lc i) (eF K Lc k)) / 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := MT_nM (H := H) S C O hB hy hr1
  rw [D2_congr h3, d2_half h1 h2, ldF2 (sm_le C.smΨ (by norm_num)) h0]

end Point

section Line

variable (T : TorL H K W θ cc R Kc r₀ r₁ ρ₀ lam ρ) (A : Field (Torus Lc) (Lie N))

include T

/-- The trace with one line and a vector. -/
theorem TorL.tr3 {u : ℝ → JT K Lc → ℝ} (hu : ∀ i, C2 fun s => u s i) :
    C2 (fun s => ∑ i, ∑ j, (nM (eF K Lc) (Phs K (W 0) (cc (s • A)) (s • A)) 0)⁻¹ i j *
      D3 (Phs K (W 0) (cc (s • A)) (s • A)) 0 (ve (eJ K Lc) (u s)) (eF K Lc i) (eF K Lc j)) ∧
    (tT fun s => ∑ i, ∑ j, (nM (eF K Lc) (Phs K (W 0) (cc (s • A)) (s • A)) 0)⁻¹ i j *
      D3 (Phs K (W 0) (cc (s • A)) (s • A)) 0 (ve (eJ K Lc) (u s)) (eF K Lc i) (eF K Lc j)) =
      tr (mm (CJt K (W 0) cc A) (cx (jv u) (V3t K (W 0) cc A))) := by
  have t := fun a b => jet_tri1 (e := eJ K Lc) (T := fun s => D3 (Phs K (W 0) (cc (s • A)) (s • A)) 0) (fun s => tri_D3 _ _)
    (fun i j k => T.d3 A _ _ _) hu a b
  have h := tT_dsum (fun i j => T.inv_c2 A i j) fun i j => (t (jF K Lc j) (jF K Lc i)).1
  refine ⟨h.1, h.2.trans ?_⟩
  unfold CJt
  rw [tr_emb jF_inj]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (t (jF K Lc j) (jF K Lc i)).2

/-- The trace with one line and two vectors. -/
theorem TorL.tr4 {u w : ℝ → JT K Lc → ℝ} (hu : ∀ i, C2 fun s => u s i) (hw : ∀ i, C2 fun s => w s i) :
    C2 (fun s => ∑ i, ∑ j, (nM (eF K Lc) (Phs K (W 0) (cc (s • A)) (s • A)) 0)⁻¹ i j *
      D4 (Phs K (W 0) (cc (s • A)) (s • A)) 0 (ve (eJ K Lc) (u s)) (ve (eJ K Lc) (w s)) (eF K Lc i) (eF K Lc j)) ∧
    (tT fun s => ∑ i, ∑ j, (nM (eF K Lc) (Phs K (W 0) (cc (s • A)) (s • A)) 0)⁻¹ i j *
      D4 (Phs K (W 0) (cc (s • A)) (s • A)) 0 (ve (eJ K Lc) (u s)) (ve (eJ K Lc) (w s)) (eF K Lc i) (eF K Lc j)) =
      tr (mm (CJt K (W 0) cc A) (cx (ox (jv u) (jv w)) fun p => V4t K (W 0) cc A p.1 p.2)) := by
  have t := fun a b => jet_qua2 (e := eJ K Lc) (T := fun s => D4 (Phs K (W 0) (cc (s • A)) (s • A)) 0) (fun s => qua_D4 _ _)
    (fun i j k l => T.d4 A _ _ _ _) hu hw a b
  have h := tT_dsum (fun i j => T.inv_c2 A i j) fun i j => (t (jF K Lc j) (jF K Lc i)).1
  refine ⟨h.1, h.2.trans ?_⟩
  unfold CJt
  rw [tr_emb jF_inj]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (t (jF K Lc j) (jF K Lc i)).2

/-- The trace with two lines. -/
theorem TorL.tr33 {u w : ℝ → JT K Lc → ℝ} (hu : ∀ i, C2 fun s => u s i) (hw : ∀ i, C2 fun s => w s i) :
    C2 (fun s => ∑ i, ∑ j, (∑ k, (nM (eF K Lc) (Phs K (W 0) (cc (s • A)) (s • A)) 0)⁻¹ i k *
        D3 (Phs K (W 0) (cc (s • A)) (s • A)) 0 (ve (eJ K Lc) (u s)) (eF K Lc j) (eF K Lc k)) *
      ∑ k, (nM (eF K Lc) (Phs K (W 0) (cc (s • A)) (s • A)) 0)⁻¹ j k *
        D3 (Phs K (W 0) (cc (s • A)) (s • A)) 0 (ve (eJ K Lc) (w s)) (eF K Lc i) (eF K Lc k)) ∧
    (tT fun s => ∑ i, ∑ j, (∑ k, (nM (eF K Lc) (Phs K (W 0) (cc (s • A)) (s • A)) 0)⁻¹ i k *
        D3 (Phs K (W 0) (cc (s • A)) (s • A)) 0 (ve (eJ K Lc) (u s)) (eF K Lc j) (eF K Lc k)) *
      ∑ k, (nM (eF K Lc) (Phs K (W 0) (cc (s • A)) (s • A)) 0)⁻¹ j k *
        D3 (Phs K (W 0) (cc (s • A)) (s • A)) 0 (ve (eJ K Lc) (w s)) (eF K Lc i) (eF K Lc k)) =
      tr (mm (mm (mm (CJt K (W 0) cc A) (cx (jv u) (V3t K (W 0) cc A))) (CJt K (W 0) cc A)) (cx (jv w) (V3t K (W 0) cc A))) := by
  have t := fun {u : ℝ → JT K Lc → ℝ} (hu : ∀ i, C2 fun s => u s i) a b => jet_tri1 (e := eJ K Lc)
    (T := fun s => D3 (Phs K (W 0) (cc (s • A)) (s • A)) 0) (fun s => tri_D3 _ _) (fun i j k => T.d3 A _ _ _) hu a b
  have h1 := fun {u : ℝ → JT K Lc → ℝ} (hu : ∀ i, C2 fun s => u s i) i j =>
    tT_sum1 (fun k => T.inv_c2 A i k) fun k => (t hu (jF K Lc k) (jF K Lc j)).1
  have h := tT_dsum (fun i j => (h1 hu i j).1) fun i j => (h1 hw j i).1
  refine ⟨h.1, h.2.trans ?_⟩
  unfold CJt
  rw [tr_emb2 jF_inj]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [(h1 hu i j).2, (h1 hw j i).2]
  exact congrArg₂ (· * ·) (Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (t hu (jF K Lc k) (jF K Lc j)).2)
    (Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (t hw (jF K Lc k) (jF K Lc i)).2)

variable (hO : ∀ e, extL K.b (K.fineSide Lc) (cc 0) e ∈ Bg N ∧ ‖extL K.b (K.fineSide Lc) (cc 0) e‖ < H.r)
  {F : Field (Torus Lc) (SU N) → ℝ} {r κ κ' : ℝ} (hr : 0 < r)
  (hF : ∀ B ∈ closedBall (0 : Field (Torus Lc) (Lie N)) r, F (expField B) - κ = oneT H K W Lc θ cc B - κ')

omit T in
/-- The conditions for the Haar density near `s = 0`. -/
theorem near_O (hc : Continuous cc) (hO : ∀ e, extL K.b (K.fineSide Lc) (cc 0) e ∈ Bg N ∧ ‖extL K.b (K.fineSide Lc) (cc 0) e‖ < H.r) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ e, extL K.b (K.fineSide Lc) (cc (s • A)) e ∈ Bg N ∧ ‖extL K.b (K.fineSide Lc) (cc (s • A)) e‖ < H.r := by
  have h0 : Tendsto (fun s : ℝ => cc (s • A)) (𝓝 0) (𝓝 (cc 0)) := by
    have : Continuous fun s : ℝ => cc (s • A) := hc.comp (by fun_prop)
    simpa using this.tendsto 0
  refine eventually_all.2 fun e => ?_
  have h1 : Tendsto (fun s : ℝ => extL K.b (K.fineSide Lc) (cc (s • A)) e) (𝓝 0) (𝓝 (extL K.b (K.fineSide Lc) (cc 0) e)) :=
    ((cd_ext (cc 0) e 0).continuousAt.tendsto).comp h0
  exact (h1.eventually (isOpen_Bg.mem_nhds (hO e).1)).and (h1.norm.eventually (gt_mem_nhds (hO e).2))

include hO hr hF

/-- **The first derivative of `F₁` along the line.** -/
theorem TorL.line1 (b : Field (Torus Lc) (Lie N)) : (tT fun s => fderiv ℝ (fun B => F (expMul B (expField (s • A)))) 0 b) =
    pr (w1J H K (W 1) cc A) (yJ K cc A b) + (1 / 2 : ℝ) • tr (mm (CJt K (W 0) cc A) (cx (yJ K cc A b) (V3t K (W 0) cc A))) := by
  have q := jet_lin (e := eJ K Lc) (T := fun s => fderiv ℝ (fun x : XT K Lc => oneD H K (W 1) (cc (s • A)) x.1) 0) (fun s => lin_fd _ _)
    (fun i => T.w1 A _) (T.y2 A b)
  have q3 := T.tr3 A (T.y2 A b)
  refine Eq.trans ?_ (congrArg₂ (· + ·) q.2 (congrArg ((1 / 2 : ℝ) • ·) q3.2))
  rw [← tT_half q.1 q3.1]
  refine tT_congr ?_
  filter_upwards [T.cht A, T.near A hr, near_O A T.S.hc.continuous hO] with s C hs hO
  rw [ve_cJ, jet1 T.S C T.O hs.1 hs.2.2.2.1 hs.2.1 hs.2.2.2.2 one_pos (hJ_tor T.O H hs.2.2.2.1 hO) hs.2.2.1 hF b]
  exact MT_d1 T.S C T.O hs.1 hs.2.2.2.1 hs.2.1 _

/-- **The second derivative of `F₁` along the line.** -/
theorem TorL.line2 (b b' : Field (Torus Lc) (Lie N)) : (tT fun s => D2 (fun B => F (expMul B (expField (s • A)))) 0 b b') =
    pr (mv (w2J H K (W 1) cc A) (yJ K cc A b)) (yJ K cc A b') + pr (w1J H K (W 1) cc A) (zJ K cc A b b') +
      (1 / 2 : ℝ) • (tr (mm (CJt K (W 0) cc A) (cx (ox (yJ K cc A b) (yJ K cc A b')) fun p => V4t K (W 0) cc A p.1 p.2)) -
        tr (mm (mm (mm (CJt K (W 0) cc A) (cx (yJ K cc A b) (V3t K (W 0) cc A))) (CJt K (W 0) cc A)) (cx (yJ K cc A b') (V3t K (W 0) cc A))) +
        tr (mm (CJt K (W 0) cc A) (cx (zJ K cc A b b') (V3t K (W 0) cc A)))) := by
  have q0 := jet_bil (e := eJ K Lc) (T := fun s => D2 (fun x : XT K Lc => oneD H K (W 1) (cc (s • A)) x.1) 0) (fun s => bil_D2 _ _)
    (fun i j => T.w2 A _ _) (T.y2 A b) (T.y2 A b')
  have q0' := (jet_lin (T := fun s => D2 (fun x : XT K Lc => oneD H K (W 1) (cc (s • A)) x.1) 0 (ve (eJ K Lc) _)) (fun s => (bil_D2 _ _).l2 _)
    (fun j => (jet_bil1 (e := eJ K Lc) (T := fun s => D2 (fun x : XT K Lc => oneD H K (W 1) (cc (s • A)) x.1) 0) (fun s => bil_D2 _ _)
      (fun i j => T.w2 A _ _) (T.y2 A b) j).1) (T.y2 A b')).1
  have q1 := jet_lin (e := eJ K Lc) (T := fun s => fderiv ℝ (fun x : XT K Lc => oneD H K (W 1) (cc (s • A)) x.1) 0) (fun s => lin_fd _ _)
    (fun i => T.w1 A _) (T.z2 A b b')
  have q4 := T.tr4 A (T.y2 A b) (T.y2 A b')
  have q33 := T.tr33 A (T.y2 A b) (T.y2 A b')
  have q3 := T.tr3 A (T.z2 A b b')
  have qs : ∀ {f g : ℝ → ℝ}, C2 f → C2 g → tT f - tT g = tT fun s => f s - g s := fun {f g} hf hg => by
    rw [eq_comm, eq_sub_iff_add_eq, ← tT_add (hf.sub hg) hg]
    exact congrArg tT (funext fun s => sub_add_cancel _ _)
  refine Eq.trans ?_ (congrArg₂ (· + ·) (congrArg₂ (· + ·) q0 q1.2)
    (congrArg ((1 / 2 : ℝ) • ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) q4.2 q33.2) q3.2)))
  rw [qs q4.1 q33.1, ← tT_add (q4.1.sub q33.1) q3.1, ← tT_add q0' q1.1, ← tT_half (q0'.add q1.1) ((q4.1.sub q33.1).add q3.1)]
  refine tT_congr ?_
  filter_upwards [T.cht A, T.near A hr, near_O A T.S.hc.continuous hO] with s C hs hO
  simp only [ve_cJ]
  rw [jet2 T.S C T.O hs.1 hs.2.2.2.1 hs.2.1 hs.2.2.2.2 one_pos (hJ_tor T.O H hs.2.2.2.1 hO) hs.2.2.1 hF b b',
    MT_d1 T.S C T.O hs.1 hs.2.2.2.1 hs.2.1, MT_d2 T.S C T.O hs.1 hs.2.2.2.1 hs.2.1]
  ring

end Line

end YMFlow.M3.Proofs.Retained
