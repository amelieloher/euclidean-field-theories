module

public import SigmaModel.Proofs.Stiff.DiskExtension.Main
public import SigmaModel.Proofs.Stiff.MatchedChangeGrid.Coordinates

/-!
# The uncut energy in site directions (P2:L2834–2837)
The regular disk energy is the remainder at the fixed centres plus the quadratic
form in the fixed frames. Its derivatives in one site are bounded by row estimates.
-/

public section

namespace SigmaModel.MatchedChangeGrid

open Compact Stiff CentreDiskExtension Finset
open scoped RealInnerProductSpace

variable {g : Grid} {d n : ℕ} {Dat : Data g n d}
variable {τ C Km K0 DR : ℝ} {Γ ξ : g.X → g.X → ℝ}

private theorem precision_row (H : Dat.Bounds τ C Km K0 DR 1 Γ ξ) (x : g.X) :
    ∑ y, |g.A Dat.φ Dat.K x y| ≤ K0 + 1 := by
  let Q := g.Q Dat.φ
  have hQ (Y : g.Y) : Q Y x ≤ 1 := by
    rw [← H.Q_sum Y]
    exact single_le_sum (fun y _ => H.Q_nonneg Y y) (mem_univ x)
  have honly (Y : g.Y) (hY : Y ≠ g.index x) : Q Y x = 0 :=
    Q_eq_zero g Dat.φ (Ne.symm hY)
  have hsum : ∑ Y, Q Y x ≤ 1 := by
    rw [sum_eq_single (g.index x) (fun Y _ hY => honly Y hY) (by simp)]
    exact hQ _
  calc
    _ ≤ ∑ y, (|Dat.K x y| + ∑ Y, Q Y x * Q Y y) := by
      refine sum_le_sum fun y _ => ?_
      change |Dat.K x y + ∑ Y, Q Y x * Q Y y| ≤ |Dat.K x y| + ∑ Y, Q Y x * Q Y y
      have habs := abs_add_le (Dat.K x y) (∑ Y, Q Y x * Q Y y)
      rwa [abs_of_nonneg (sum_nonneg fun Y _ => mul_nonneg (H.Q_nonneg Y x) (H.Q_nonneg Y y))]
        at habs
    _ = (∑ y, |Dat.K x y|) + ∑ Y, Q Y x := by
      rw [sum_add_distrib]
      apply congrArg (fun r : ℝ => (∑ y, |Dat.K x y|) + r)
      rw [sum_comm]
      exact sum_congr rfl fun Y _ => by
        rw [← mul_sum]
        change Q Y x * (∑ y, g.Q Dat.φ Y y) = Q Y x
        rw [H.Q_sum, mul_one]
    _ ≤ _ := add_le_add (H.K_mass x) hsum

private theorem quad_fderiv_bound (H : Dat.Bounds τ C Km K0 DR 1 Γ ξ)
    {u : g.X → Amb d} (hu : u ∈ Data.box τ) (x : g.X) {v : Amb d} (hv : ‖v‖ ≤ 1) :
    |fderiv ℝ (fun w => quadForm (g.A Dat.φ Dat.K) (Dat.frameL w)) u (Pi.single x v)| ≤
      K0 + 1 := by
  let A := g.A Dat.φ Dat.K
  have h (y : g.X) : ‖Dat.frameL u y‖ ≤ 1 := by
    rw [Dat.frameL_apply, Dat.T.norm_e]
    exact (Data.le_half_of_box H hu y).trans (by norm_num)
  change |fderiv ℝ (quadForm A ∘ Dat.frameL) u (Pi.single x v)| ≤ K0 + 1
  rw [fderiv_comp_at (f := quadForm A) (Q := Dat.frameL)
    (contDiff_quadForm (m := 2) A).contDiffAt Dat.frameL.contDiff.contDiffAt,
    Dat.frameL.fderiv, Dat.frameL_single, fderiv_quadForm A (Data.A_symm H)]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [Dat.T.norm_e]
  have hA : ‖∑ y, A x y • Dat.frameL u y‖ ≤ K0 + 1 := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun y _ => ?_).trans (precision_row H x))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (h y)
  exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans hA

private theorem quad_hess_bound (H : Dat.Bounds τ C Km K0 DR 1 Γ ξ)
    (u : g.X → Amb d) (x : g.X) {v w : Amb d} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |hess (fun a => quadForm (g.A Dat.φ Dat.K) (Dat.frameL a)) u
      (Pi.single x v) (Pi.single x w)| ≤ K0 + 1 := by
  let A := g.A Dat.φ Dat.K
  rw [hess_comp_clm Dat.frameL (f := quadForm A) (contDiff_quadForm (m := 2) A).contDiffAt,
    Dat.frameL_single, Dat.frameL_single, hess_quadForm A (Data.A_symm H), abs_mul]
  have hnorm := abs_real_inner_le_norm (Dat.T.e x v) (Dat.T.e x w)
  rw [Dat.T.norm_e, Dat.T.norm_e] at hnorm
  have ha : |A x x| ≤ K0 + 1 :=
    (single_le_sum (fun y _ => abs_nonneg (A x y)) (mem_univ x)).trans (precision_row H x)
  exact (mul_le_of_le_one_right (abs_nonneg _) (hnorm.trans
    ((mul_le_of_le_one_right (norm_nonneg _) hw).trans hv))).trans ha

private theorem energy_bounds (H : Dat.Bounds τ C Km K0 DR 1 Γ ξ) {K S : ℝ}
    (hK : 0 ≤ K)
    (hdiag : ∀ x, Dat.kernel C Km DR 1 Γ ξ x x ≤ K)
    (hrow : ∀ x, ∑ y, Dat.kernel C Km DR 1 Γ ξ y x ≤ K * S)
    {u : g.X → Amb d} (hu : u ∈ Data.box τ) (x : g.X)
    {v w : Amb d} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    let F := fun a => Dat.F a + quadForm (g.A Dat.φ Dat.K) (Dat.frameL a)
    ContDiffAt ℝ 2 F u ∧
    |fderiv ℝ F u (Pi.single x v)| ≤ Data.gradConst C K0 DR 1 + K * S + (K0 + 1) ∧
    |hess F u (Pi.single x v) (Pi.single x w)| ≤ K + (K0 + 1) := by
  have hF : ContDiffAt ℝ 2 Dat.F u :=
    (Data.contDiffAt_F H hu).of_le (WithTop.coe_le_coe.mpr le_top)
  have hQ : ContDiffAt ℝ 2 (fun a => quadForm (g.A Dat.φ Dat.K) (Dat.frameL a)) u :=
    contDiff_quad_frame.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨hF.add hQ, ?_, ?_⟩
  · rw [fderiv_fun_add (hF.differentiableAt (by norm_num))
      (hQ.differentiableAt (by norm_num)), add_apply]
    refine (abs_add_le _ _).trans (add_le_add ?_ (quad_fderiv_bound H hu x hv))
    have h := Data.abs_fderiv_F_le H hrow hu x hv
    have ht : τ^2 ≤ 1 := pow_le_one₀ H.τ_pos.le H.τ_le
    have hC : 0 ≤ Data.gradConst C K0 DR 1 + K * S := by
      have hh := (abs_nonneg _).trans h
      exact nonneg_of_mul_nonneg_left hh (pow_pos H.τ_pos _)
    exact h.trans (mul_le_of_le_one_right hC ht)
  · rw [hess_add hF hQ]
    refine (abs_add_le _ _).trans (add_le_add ?_ (quad_hess_bound H u x hv hw))
    exact (Data.abs_hess_F_le H hu x x hv hw).trans
      ((mul_le_mul_of_nonneg_left (hdiag x) H.τ_pos.le).trans
        (mul_le_of_le_one_left hK H.τ_le))

open GluedCovariance

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private noncomputable def padding (i : g.X ↪ ι) (z : EuclidCoords ι d) : ℝ := by
  classical
  exact ∑ x : ι, if x ∈ Set.range i then 0 else ‖euclidSite z x‖^2/2

private theorem contDiff_padding (i : g.X ↪ ι) : ContDiff ℝ 2 (padding (d := d) i) := by
  classical
  unfold padding
  refine ContDiff.sum fun x _ => ?_
  by_cases hx : x ∈ Set.range i
  · simpa only [ite_eq_left hx] using
      (contDiff_const : ContDiff ℝ 2 (fun _ : EuclidCoords ι d => (0 : ℝ)))
  · simp only [ite_eq_right hx]
    have hQ : ContDiff ℝ 2 (fun v : Amb d => ‖v‖^2) := contDiff_norm_sq ℝ
    change ContDiff ℝ 2 (fun z => ‖siteProj x z‖^2/2)
    exact (hQ.comp (siteProj x).contDiff).div_const 2

private theorem padding_slice (i : g.X ↪ ι) (z : EuclidCoords ι d) (x : ι) (v : Amb d) :
    padding i (siteIns x v + z) - padding i z =
      if x ∈ Set.range i then 0 else ‖v + euclidSite z x‖^2/2 - ‖euclidSite z x‖^2/2 := by
  classical
  rw [padding, padding, ← sum_sub_distrib]
  rw [sum_eq_single x]
  · rw [site_add_siteIns, ite_eq_left rfl]
    split_ifs <;> simp
  · intro y _ hy
    rw [site_add_siteIns, ite_eq_right hy, zero_add, sub_self]
  · simp

private theorem quadraticUnit_derivs {v a b : Amb d} :
    let Q := fun w : Amb d => ‖w‖^2/2
    fderiv ℝ Q v a = inner ℝ v a ∧ hess Q v a b = inner ℝ a b := by
  let Q := fun w : Amb d => ‖w‖^2/2
  have hQ : fderiv ℝ Q = (innerSL ℝ : Amb d →L[ℝ] Amb d →L[ℝ] ℝ) := by
    funext w
    have hs : DifferentiableAt ℝ (fun w : Amb d => ‖w‖^2) w :=
      (contDiff_norm_sq ℝ (E := Amb d) (n := 2)).contDiffAt.differentiableAt (by norm_num)
    have h := (hs.hasFDerivAt.const_mul (2 : ℝ)⁻¹).fderiv
    rw [congrFun fderiv_norm_sq w] at h
    have hQeq : Q = fun a => (2 : ℝ)⁻¹ * ‖a‖ ^ 2 := by
      funext a
      dsimp [Q]
      ring
    rw [hQeq, h]
    ext u
    simp [smul_eq_mul]
  exact ⟨by rw [hQ]; rfl, by rw [hess, hQ, ContinuousLinearMap.fderiv]; rfl⟩

private theorem padding_bounds (i : g.X ↪ ι) (z : EuclidCoords ι d) (x : ι)
    (hz : ‖euclidSite z x‖ ≤ 1) (v w : Amb d) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |fderiv ℝ (padding i) z (siteIns x v)| ≤ 1 ∧
    |hess (padding i) z (siteIns x v) (siteIns x w)| ≤ 1 := by
  classical
  let L := siteIns (d := d) x
  let f := fun a : Amb d => padding i (L a + z)
  have hf : fderiv ℝ f 0 v = fderiv ℝ (padding i) z (L v) := by
    have hs := (contDiff_padding (d := d) i).contDiffAt (x := L 0 + z)
    have h := hs.differentiableAt (by norm_num)
    simpa only [map_zero, zero_add] using fderiv_comp_affine L z (u := 0) h v
  have hh : hess f 0 v w = hess (padding i) z (L v) (L w) := by
    have h := (contDiff_padding (d := d) i).contDiffAt (x := L 0 + z)
    simpa only [map_zero, zero_add] using hess_comp_affine L z (u := 0) h v w
  change |fderiv ℝ (padding i) z (L v)| ≤ 1 ∧ |hess (padding i) z (L v) (L w)| ≤ 1
  rw [← hf, ← hh]
  by_cases hx : x ∈ Set.range i
  · have he : f = fun _ => padding i z := funext fun a => by
      have h := padding_slice i z x a
      rw [ite_eq_left hx] at h
      exact sub_eq_zero.mp h
    rw [he]
    simp [hess]
  · let r := euclidSite z x
    let Q := fun a : Amb d => ‖a‖^2/2
    have he : f = fun a => Q (a + r) + (padding i z - Q r) := funext fun a => by
      have h := padding_slice i z x a
      rw [ite_eq_right hx] at h
      change f a - padding i z = Q (a+r) - Q r at h
      linarith only [h]
    have hQ : ContDiff ℝ 2 Q := (contDiff_norm_sq ℝ).div_const 2
    have hQr : ContDiffAt ℝ 2 (fun a : Amb d => Q (a+r)) 0 :=
      hQ.contDiffAt.comp 0 (contDiffAt_id.add contDiffAt_const)
    rw [he, fderiv_fun_add (hQr.differentiableAt (by norm_num)) (differentiableAt_const _),
      fderiv_fun_const, hess_add hQr contDiffAt_const]
    have hzero : hess (fun _ : Amb d => padding i z - Q r) 0 v w = 0 := by simp [hess]
    simp only [Pi.zero_apply, hzero, add_zero]
    have hd := fderiv_comp_affine (ContinuousLinearMap.id ℝ (Amb d)) r
      (u := 0) (hQ.contDiffAt.differentiableAt (by norm_num)) v
    have hh' := hess_comp_affine (ContinuousLinearMap.id ℝ (Amb d)) r
      (u := 0) hQ.contDiffAt v w
    simp only [ContinuousLinearMap.id_apply, zero_add] at hd hh'
    rw [hd, hh', (quadraticUnit_derivs (v := r) (a := v) (b := w)).1,
      (quadraticUnit_derivs (v := r) (a := v) (b := w)).2]
    exact ⟨(abs_real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hz),
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hw).trans hv)⟩

private theorem diskBase_eq_fullEnergy {D : ConditionalData g d} (V : Config g.Y (d+1))
    (E : Frame d g.X) (Dat : Data g (d+1) d)
    (hS : ∀ x, Dat.T.S x = (D.centres V x : Amb (d+1))) (he : ∀ x a, Dat.T.e x a = E x a)
    (hφ : Dat.φ = D.φ) (hK : Dat.K = D.incoming.K)
    (hV : Dat.V = fun Y => (V Y : Amb (d+1)))
    (hrem : Dat.rem = normalizedExtension (remainder D.incoming.K D.incoming.U))
    (hlz : Dat.lz = historyLog D V) (hb : Dat.b = D.b)
    (H : Dat.Bounds D.tests.τ C Km K0 DR 1 Γ ξ)
    (i : g.X ↪ ι) (z : EuclidCoords ι d)
    (hz : ∀ x, ‖euclidSite z x‖ ≤ D.tests.τ / 32) :
    let u := siteL g.X d (pullL i z)
    diskBase D V E i z =
      Dat.F u + quadForm (g.A Dat.φ Dat.K) (Dat.frameL u) + padding i z := by
  have hsite (x : g.X) : euclidSite (pullL i z) x = euclidSite z (i x) := rfl
  have hbase := (centreExtension_eq_base D V E (z := pullL i z) H.τ_pos
    (fun x => hsite x ▸ hz (i x))).symm
  have hext := centreExtension_eq_pot D V E Dat hS he hφ hK hV hrem hlz hb H (pullL i z)
  rw [← hbase] at hext
  have hcut : cutSites D.trunc D.tests.τ (siteL g.X d (pullL i z)) =
      siteL g.X d (pullL i z) := by
    funext x
    rw [cutSites, siteL_apply, hsite]
    exact cut_eq_self _ H.τ_pos (hz (i x))
  have hpad : diskBase D V E i z =
      diskBase D V E (Function.Embedding.refl g.X) (pullL i z) + padding i z := by
    classical
    simp [diskBase, hsite, padding]
  rw [hpad, hext, pot, hcut]

private theorem transfer_disk_bounds {D : ConditionalData g d} {V : Config g.Y (d+1)}
    {E : Frame d g.X} {F : (g.X → Amb d) → ℝ} (i : g.X ↪ ι)
    {z : EuclidCoords ι d} (hz : z ∈ diskDomain D.tests.σ)
    {J K : ℝ} (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (hEq : Set.EqOn (diskBase D V E i)
      (fun z => F (siteL g.X d (pullL i z)) + padding i z) (diskDomain D.tests.σ))
    (hF : ContDiffAt ℝ 2 F (siteL g.X d (pullL i z)))
    (hz₁ : ∀ x, ‖euclidSite z x‖ ≤ 1)
    (hjets : ∀ x (v w : Amb d), ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      |fderiv ℝ F (siteL g.X d (pullL i z)) (Pi.single x v)| ≤ J ∧
      |hess F (siteL g.X d (pullL i z)) (Pi.single x v) (Pi.single x w)| ≤ K) :
    ContDiffAt ℝ 2 (diskBase D V E i) z ∧
      ∀ x (v w : Amb d), ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
        |fderiv ℝ (diskBase D V E i) z (siteIns x v)| ≤ J+1 ∧
        |hess (diskBase D V E i) z (siteIns x v) (siteIns x w)| ≤ K+1 := by
  let L := (siteL g.X d).comp (pullL (d := d) i)
  let f := F ∘ L
  have hf : ContDiffAt ℝ 2 f z := hF.comp z L.contDiff.contDiffAt
  have hp := (contDiff_padding (d := d) i).contDiffAt (x := z)
  have heq : diskBase D V E i =ᶠ[nhds z] fun w => f w + padding i w :=
    Filter.mem_of_superset ((isOpen_diskDomain _).mem_nhds hz) hEq
  refine ⟨(hf.add hp).congr_of_eventuallyEq heq, fun x v w hv hw => ?_⟩
  have hL (q : Amb d) (y : g.X) : L (siteIns x q) y = if i y = x then q else 0 :=
    pull_siteIns_apply i x q y
  have hcore : |fderiv ℝ f z (siteIns x v)| ≤ J ∧
      |hess f z (siteIns x v) (siteIns x w)| ≤ K := by
    have hF' : ContDiffAt ℝ 2 F (L z) := hF
    have hh := hess_comp_clm L hF' (siteIns x v) (siteIns x w)
    change hess f z (siteIns x v) (siteIns x w) = _ at hh
    rw [fderiv_comp_at (Q := L) hF' L.contDiff.contDiffAt, L.fderiv, hh]
    by_cases hx : x ∈ Set.range i
    · obtain ⟨y, rfl⟩ := hx
      have hl (q : Amb d) : L (siteIns (i y) q) = Pi.single y q := by
        funext u
        rw [hL, Pi.single_apply]
        simp only [i.injective.eq_iff]
      rw [hl, hl]
      exact hjets y v w hv hw
    · have hl (q : Amb d) : L (siteIns x q) = 0 := by
        funext y
        rw [hL, ite_eq_right (fun h => hx ⟨y,h⟩)]
        rfl
      rw [hl, hl]
      simp [hJ, hK]
  have hpad := padding_bounds i z x (hz₁ x) v w hv hw
  have heq₂ : hess (diskBase D V E i) z = hess (fun w => f w + padding i w) z :=
    heq.fderiv.fderiv_eq
  rw [heq.fderiv_eq, heq₂, fderiv_fun_add (hf.differentiableAt (by norm_num))
    (hp.differentiableAt (by norm_num)), add_apply, hess_add hf hp]
  exact ⟨(abs_add_le _ _).trans (add_le_add hcore.1 hpad.1),
    (abs_add_le _ _).trans (add_le_add hcore.2 hpad.2)⟩

/-- Uniform first and second derivatives in one disk site at fixed coarse field and frame. -/
theorem uniform_diskBase_bounds (d : ℕ) (hd : 2 ≤ d) (B a vh : ℝ) (hB : 0 < B) (ha : 0 < a)
    (hvh : 0 < vh) (csp : ℝ) (hcsp : 0 < csp) :
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ (L : ℝ)*csp →
    ∀ M M' p Cc ac : ℝ, 0 < M → 0 < M' → 0 < Cc → 0 < ac →
    ∃ τ₀ K : ℝ, 0 < τ₀ ∧ 0 < K ∧
    ∀ (tests : Tests), ConditionalRadii tests τ₀ (1/128) →
    ∀ (j : ℕ) (Ader : ℕ → ℝ) (Ch ch : ℝ), 0 < Ch → 0 < ch →
    ∀ (g : Grid) (D : ConditionalData g d) (c : ℝ), g.L = L → D.tests = tests →
      max 1 (Real.log Ch / ch) ≤ D.b →
      D.Input c B a csp M' p Cc ac Ch ch vh (fun _ => M) Ader j →
    ∀ V ∈ chart (2*tests.τ), ∀ E : Frame d g.X,
      Stiff.IsFrame (fun x => (D.centres V x : Amb (d+1))) E →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (i : g.X ↪ ι),
    ∀ z ∈ diskDomain tests.σ,
      ContDiffAt ℝ 2 (diskBase D V E i) z ∧
      ∀ x (v w : Amb d), ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
        |fderiv ℝ (diskBase D V E i) z (siteIns x v)| ≤ K ∧
        |hess (diskBase D V E i) z (siteIns x v) (siteIns x w)| ≤ K := by
  obtain ⟨L₀, hL₀, hgeo⟩ := centre_geometry (d+1) (by omega) a B ha hB
  refine ⟨L₀, hL₀, fun L hL hLcsp M M' p Cc ac hM hM' hCc hac => ?_⟩
  obtain ⟨C, τg, hC, hτg, hgeom⟩ := hgeo Cc ac hCc hac
  obtain ⟨DR, τR, hDR, hτR, hremb⟩ := remainder_bounds (d+1) (by omega) B csp M M'
    hB hcsp hM hM'
  let ρ := min 1 (vh / 4)
  have hρ0 : 0 < ρ := lt_min one_pos (by positivity)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρv : ρ ≤ vh / 4 := min_le_right _ _
  have hL10 := hL₀.trans hL
  have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  obtain ⟨S0, hS0, hsum0⟩ := CompactMinimumComparison.graph_exp_mass (div_pos hρ0 hLr)
  obtain ⟨S2, hS2, hsum2⟩ := torus_sq_exp_mass (div_pos hρ0 hLr)
  let Km := B * (S0+S2)
  let K0 := B * S0
  let Kc := majorantConst B C Km DR vh
  have hKc : 0 < Kc := by dsimp [Kc, Km, majorantConst]; positivity
  let G := Data.gradConst C K0 DR 1
  have hG : 0 ≤ G := by dsimp [G, K0, Data.gradConst]; positivity
  let K := G + Kc*(S0+1) + K0 + 2
  have hK : 0 < K := by dsimp [K, K0]; positivity
  let τ₀ := min 1 (min (1 / (10 * (2 * C + 1))) (min τg τR))
  refine ⟨τ₀, K, lt_min one_pos (lt_min (by positivity) (lt_min hτg hτR)), hK, ?_⟩
  intro tests hrad j Ader Ch ch hCh hch g D c hgL ht hb hin V hV E hE ι _ _ i z hz
  obtain ⟨hg, hφ, _, hprec, hquad, hstep, hbτ, ⟨Sstar, hcent⟩, hhist⟩ := hin
  subst tests L
  obtain ⟨hτ, hττ, hσ, hστ, _, _⟩ := hrad
  have hτ1 : D.tests.τ ≤ 1 := hττ.trans (min_le_left _ _)
  have hτC : (2 * C + 1) * D.tests.τ ≤ 1 / 10 := by
    have h := hττ.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hτg' : D.tests.τ ≤ τg :=
    hττ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτR' : D.tests.τ ≤ τR :=
    hττ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hV4 : V ∈ chart (4*D.tests.τ) := fun e => (hV e).trans_le (by linarith)
  obtain ⟨_, _, _, hAP, hPsum, hPred⟩ := hprec
  obtain ⟨hKsym, hKrow, _, hKdec⟩ := hquad
  have hcentre (x : g.X) : ‖(D.centres V x : Amb (d+1)) - g.T D.φ D.incoming.K V x‖ ≤
      Cc * (D.tests.τ ^ 2 * g.majorant ac V x + g.majorant ac V x ^ 2) :=
    (hcent.2.2.2.2 V hV4 x).2.2
  obtain ⟨hnear, hpred, hstp⟩ := hgeom g hg hL D.φ D.incoming.K hPsum hPred _ hτ
    hτg' V (fun e => (hV e).le) (fun x => (D.centres V x : Amb (d+1))) hcentre
  have hR : 3 ≤ g.fine :=
    hg.1.trans (le_trans (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le two_pos hg.2.1)) hg.2.2.1)
  have hrem := hremb g.fine hR _ hτ hτR' hτ1 D.b p D.incoming.U D.incoming.K hstep hKdec
  obtain ⟨Dat, hS, he, hDφ, hDK, hDV, hDrem, hDlz, hDb, H⟩ :=
    exists_data D V E hE hg hL10 hφ hτ hτ1 hC hτC hB hDR hρ0 hρ1 hLcsp hvh hch hCh hb hbτ hV4
      hAP hKsym hKrow hKdec hhist hnear hpred hstp hrem (hsum0 g.fine) (hsum2 g.fine)
  have hKe (x y : g.X) : |Dat.K x y| ≤ B * Real.exp (-(2 * ρ / g.L) * siteDist x y) := by
    rw [hDK]
    refine (hKdec x y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB.le)
    have h₁ : 2 * ρ / g.L ≤ 2 * csp := by
      rw [div_le_iff₀ hLr]
      linarith
    exact mul_le_mul_of_nonneg_right (by linarith : -2*csp ≤ -(2*ρ/g.L)) (Nat.cast_nonneg _)
  have hker := kernel_le Dat hg hC.le (show 0 ≤ Km by dsimp [Km]; positivity)
    hDR.le hρ0.le hρ1 hρv hKe
  let Γ₀ : g.X → g.X → ℝ := fun x y => DR * Real.exp (-(2 * ρ / g.L) * siteDist x y)
  let ξ₀ : g.X → g.X → ℝ := fun x y => Real.exp (-vh * siteDist (g.index x) (g.index y))
  have hdiag (x : g.X) : Dat.kernel C Km DR 1 Γ₀ ξ₀ x x ≤ Kc := by
    have h := hker x x
    rwa [siteDist_self_eq, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h
  have hrow (x : g.X) : ∑ y, Dat.kernel C Km DR 1 Γ₀ ξ₀ y x ≤ Kc * S0 := by
    refine (sum_le_sum fun y _ => hker y x).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ((sum_le_sum fun y _ => ?_).trans (hsum0 g.fine x)) hKc.le
    rw [siteDist_symm_eq y x]
    apply Real.exp_le_exp.mpr
    refine mul_le_mul_of_nonneg_right (neg_le_neg ?_) (Nat.cast_nonneg _)
    exact div_le_div_of_nonneg_right (by linarith) hLr.le
  have hrad' (z : EuclidCoords ι d) (hz : z ∈ diskDomain D.tests.σ) (x : ι) :
      ‖euclidSite z x‖ ≤ D.tests.τ/32 := by
    have h := (hz x).le.trans (diskRadius_le_two_mul hσ.le)
    linarith
  let F := fun u => Dat.F u + quadForm (g.A Dat.φ Dat.K) (Dat.frameL u)
  have hbox : siteL g.X d (pullL i z) ∈ Data.box D.tests.τ := by
    intro x
    rw [siteL_apply]
    change ‖euclidSite z (i x)‖ < D.tests.τ / 8
    linarith [hrad' z hz (i x)]
  have hF : ContDiffAt ℝ 2 F (siteL g.X d (pullL i z)) :=
    ((Data.contDiffAt_F H hbox).add contDiff_quad_frame.contDiffAt).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hJ : 0 ≤ G + Kc*S0 + (K0+1) := by dsimp [K0]; positivity
  have hK' : 0 ≤ Kc + (K0+1) := by dsimp [K0]; positivity
  obtain ⟨hsm, hjets⟩ := transfer_disk_bounds i hz hJ hK'
    (fun w hw => diskBase_eq_fullEnergy V E Dat hS he hDφ hDK hDV hDrem hDlz hDb H i w
      (hrad' w hw)) hF
    (fun x => by linarith [hrad' z hz x])
    (fun x v w hv hw => (energy_bounds H hKc.le hdiag hrow hbox x hv hw).2)
  refine ⟨hsm, fun x v w hv hw => ?_⟩
  exact ⟨(hjets x v w hv hw).1.trans (by dsimp [K]; linarith),
    (hjets x v w hv hw).2.trans (by dsimp [K]; nlinarith only [hG, hS0, hKc])⟩

end SigmaModel.MatchedChangeGrid
