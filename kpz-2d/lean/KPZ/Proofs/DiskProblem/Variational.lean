module

public import KPZ.Proofs.DiskProblem.GroundState
public import KPZ.Proofs.DiskProblem.JetClosure
import KPZ.Proofs.DiskProblem.Potential
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import KPZ.Proofs.Common.DiskVariation

/-!
# The minimum in the disk jet space

The ground state identity extends to the disk jet closure by continuity of the
bounded-potential bilinear form. Coercivity on homogeneous variations gives
uniqueness. The Hilbert space representation of the quadratic form follows
KPZ's foundation proof `KPZ.Foundations.diskInfimum`.
-/

open Filter Laplacian MeasureTheory Metric Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace KPZ.DiskProblem

public noncomputable section

private def jetOne : DiskJet := smoothJet (fun _ => 1) contDiff_const

private theorem jetOne_fst : (jetOne.1 : Plane → ℝ) =ᵐ[diskVolume] fun _ => 1 :=
  smoothJet_fst _ _

private theorem jetOne_snd : (jetOne.2 : Plane → Plane) =ᵐ[diskVolume] fun _ => 0 := by
  unfold jetOne
  simpa only [gradient_fun_const'] using smoothJet_snd (fun _ => 1) contDiff_const

private def boundedWeight (w : Plane → ℝ) (hw : Continuous w) : Lp ℝ ⊤ diskVolume :=
  (memLp_disk_of_continuous hw ⊤).toLp w

private def jetForm (W : Lp ℝ ⊤ diskVolume) (p q : DiskJet) : ℝ :=
  ⟪p.2, q.2⟫ - ⟪(W • p.1 : Lp ℝ 2 diskVolume), q.1⟫

private theorem continuous_jetForm (W : Lp ℝ ⊤ diskVolume) :
    Continuous (fun r : DiskJet × DiskJet => jetForm W r.1 r.2) :=
  ((continuous_snd.comp continuous_fst).inner (continuous_snd.comp continuous_snd)).sub
    (((KPZ.continuous_weight_smul W).comp (continuous_fst.comp continuous_fst)).inner
      (continuous_fst.comp continuous_snd))

private theorem jetForm_integral {w : Plane → ℝ} (hw : Continuous w) (p q : DiskJet) :
    jetForm (boundedWeight w hw) p q =
      ∫ x, (⟪p.2 x, q.2 x⟫ - w x * p.1 x * q.1 x) ∂diskVolume := by
  let W := boundedWeight w hw
  have hW : (W : Plane → ℝ) =ᵐ[diskVolume] w := (memLp_disk_of_continuous hw ⊤).coeFn_toLp
  have hS := Lp.coeFn_lpSMul W p.1 (r := 2)
  have he : (fun x => inner ℝ ((W • p.1 : Lp ℝ 2 diskVolume) x) (q.1 x)) =ᵐ[diskVolume]
      fun x => w x * p.1 x * q.1 x := by
    filter_upwards [hW, hS] with x hx hSx
    rw [hSx, Pi.smul_apply', smul_eq_mul, hx]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  change ⟪p.2, q.2⟫ - ⟪(W • p.1 : Lp ℝ 2 diskVolume), q.1⟫ = _
  rw [L2.inner_def, L2.inner_def, integral_sub (L2.integrable_inner p.2 q.2)
    ((L2.integrable_inner (W • p.1 : Lp ℝ 2 diskVolume) q.1).congr he), integral_congr_ae he]

private theorem jetForm_symm {w : Plane → ℝ} (hw : Continuous w) (p q : DiskJet) :
    jetForm (boundedWeight w hw) p q = jetForm (boundedWeight w hw) q p := by
  rw [jetForm_integral hw, jetForm_integral hw]
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_comm (q.2 x) (p.2 x)]
  ring

private theorem jetForm_add_right (W : Lp ℝ ⊤ diskVolume) (p q r : DiskJet) :
    jetForm W p (q + r) = jetForm W p q + jetForm W p r := by
  simp only [jetForm, Prod.snd_add, Prod.fst_add, inner_add_right]
  ring

private theorem norm_sq_integral {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p : Lp F 2 diskVolume) :
    ‖p‖ ^ 2 = ∫ x, ‖p x‖ ^ 2 ∂diskVolume := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem jetCoercive {w χ : Plane → ℝ} (hw : Continuous w)
    (hχ : ContDiff ℝ ∞ χ) {m : ℝ} (hm : 0 < m)
    (hpos : ∀ x : Plane, ‖x‖ < 1 → m ≤ χ x)
    (heq : ∀ x : Plane, ‖x‖ < 1 → Δ χ x + w x * χ x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ closure smoothDiskJets,
      c * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) ≤ jetForm (boundedWeight w hw) q q := by
  obtain ⟨c, hc, hco⟩ := coercive_diskVariation hw hχ hm hpos heq
  refine ⟨c, hc, ?_⟩
  have hcont : Continuous fun q : DiskJet => c * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) :=
    continuous_const.mul (continuous_fst.norm.pow 2 |>.add (continuous_snd.norm.pow 2))
  have hcont' : Continuous fun q : DiskJet => jetForm (boundedWeight w hw) q q :=
    (continuous_jetForm _).comp (continuous_id.prodMk continuous_id)
  have hclosed := isClosed_le hcont hcont'
  apply closure_minimal _ hclosed
  rintro q ⟨h, hh, hv, hg⟩
  change c * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) ≤ jetForm (boundedWeight w hw) q q
  rw [norm_sq_integral, norm_sq_integral, jetForm_integral hw]
  have hv' : (∫ x, ‖q.1 x‖ ^ 2 ∂diskVolume) = ∫ x, h x ^ 2 ∂diskVolume := by
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    simp only [hx, Real.norm_eq_abs, sq_abs]
  have hg' : (∫ x, ‖q.2 x‖ ^ 2 ∂diskVolume) = ∫ x, ‖gradient h x‖ ^ 2 ∂diskVolume :=
    integral_congr_ae (hg.mono fun _ hx => by dsimp only; rw [hx])
  have he : (∫ x, (⟪q.2 x, q.2 x⟫ - w x * q.1 x * q.1 x) ∂diskVolume) =
      ∫ x, (‖gradient h x‖ ^ 2 - w x * h x ^ 2) ∂diskVolume := by
    apply integral_congr_ae
    filter_upwards [hv, hg] with x hx hy
    simp only [hx, hy, real_inner_self_eq_norm_sq, pow_two, mul_assoc]
  rw [hv', hg', he]
  exact hco h hh

private theorem jetStationary {w χ : Plane → ℝ} (hw : Continuous w)
    (hχ : ContDiff ℝ ∞ χ)
    (heq : ∀ x : Plane, ‖x‖ < 1 → Δ χ x + w x * χ x = 0)
    (q : DiskJet) (hq : q ∈ closure smoothDiskJets) :
    jetForm (boundedWeight w hw) (smoothJet χ ((contDiff_infty.mp hχ) 1)) q = 0 := by
  let p := smoothJet χ ((contDiff_infty.mp hχ) 1)
  have hc : Continuous (jetForm (boundedWeight w hw) p) :=
    (continuous_jetForm _).comp (continuous_const.prodMk continuous_id)
  have hclosed : IsClosed {r | jetForm (boundedWeight w hw) p r = 0} :=
    isClosed_eq hc continuous_const
  refine closure_minimal ?_ hclosed hq
  rintro r ⟨h, hh, hv, hg⟩
  change jetForm (boundedWeight w hw) p r = 0
  rw [jetForm_integral hw]
  have he : (∫ x, (⟪p.2 x, r.2 x⟫ - w x * p.1 x * r.1 x) ∂diskVolume) =
    ∫ x, (⟪gradient χ x, gradient h x⟫ - w x * χ x * h x) ∂diskVolume := by
    apply integral_congr_ae
    filter_upwards [hv, hg, smoothJet_fst χ ((contDiff_infty.mp hχ) 1),
      smoothJet_snd χ ((contDiff_infty.mp hχ) 1)] with x hx hy h₁ h₂
    change p.1 x = χ x at h₁
    change p.2 x = gradient χ x at h₂
    rw [hx, hy, h₁, h₂]
  rw [he]
  have hχ₁ := (contDiff_infty.mp hχ) 1
  have hh₁ := (contDiff_infty.mp hh.1) 1
  have hi : Integrable (fun x => ⟪gradient χ x, gradient h x⟫) diskVolume :=
    integrable_disk_of_continuous ((continuous_diskGradient hχ₁).inner (continuous_diskGradient hh₁))
  have hj : Integrable (fun x => w x * χ x * h x) diskVolume :=
    integrable_disk_of_continuous ((hw.mul hχ.continuous).mul hh.1.continuous)
  rw [integral_sub hi hj, integral_diskGradient_inner ((contDiff_infty.mp hχ) 2) hh, ← integral_neg]
  have hrel : (∫ x, -(Δ χ x * h x) ∂diskVolume) = ∫ x, w x * χ x * h x ∂diskVolume := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume)
      (isOpen_ball (x := (0 : Plane)) (ε := 1)).measurableSet] with x hx
    have hhx : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
    rw [eq_neg_of_add_eq_zero_left (heq x hhx), neg_mul, neg_neg]
  rw [hrel, sub_self]

private theorem sub_mem_smoothDiskJets {p q : DiskJet}
    (hp : p ∈ smoothDiskJets) (hq : q ∈ smoothDiskJets) : p - q ∈ smoothDiskJets := by
  obtain ⟨f, hf, hfv, hfg⟩ := hp
  obtain ⟨g, hg, hgv, hgg⟩ := hq
  have hs : Function.support (f - g) ⊆ Function.support f ∪ Function.support g := by
    intro x hx
    by_contra hh
    simp only [mem_union, Function.mem_support, not_or, not_ne_iff] at hh
    exact hx (sub_eq_zero.mpr (hh.1.trans hh.2.symm))
  have ht : tsupport (f - g) ⊆ ball (0 : Plane) 1 := by
    exact (closure_mono hs).trans (by rw [closure_union]; exact union_subset hf.2 hg.2)
  have he (x : Plane) : gradient (f - g) x = gradient f x - gradient g x := by
    apply (InnerProductSpace.toDual ℝ Plane).injective
    simp only [toDual_gradient, map_sub]
    exact (((((contDiff_infty.mp hf.1) 1).differentiable one_ne_zero x).hasFDerivAt).sub
      (((contDiff_infty.mp hg.1) 1).differentiable one_ne_zero x).hasFDerivAt).fderiv
  refine ⟨f - g, ⟨hf.1.sub hg.1, ht⟩, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_sub p.1 q.1, hfv, hgv] with x hx hy hz
    exact hx.trans (by simp only [Pi.sub_apply, hy, hz])
  · filter_upwards [Lp.coeFn_sub p.2 q.2, hfg, hgg] with x hx hy hz
    exact hx.trans (by simp only [Pi.sub_apply, hy, hz, he])

private theorem sub_mem_diskClosure {p q : DiskJet}
    (hp : p ∈ closure smoothDiskJets) (hq : q ∈ closure smoothDiskJets) :
    p - q ∈ closure smoothDiskJets :=
  map_mem_closure₂ continuous_sub hp hq (fun _ hx _ hy => sub_mem_smoothDiskJets hx hy)

private theorem smoothJet_sub_one_add (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) :
    smoothJet (fun x => f x - 1) (hf.sub contDiff_const) + jetOne = smoothJet f hf := by
  let p := smoothJet (fun x => f x - 1) (hf.sub contDiff_const)
  let q := smoothJet f hf
  have hgrad : gradient (fun x => f x - 1) = gradient f := by
    funext x
    apply (InnerProductSpace.toDual ℝ Plane).injective
    simp only [toDual_gradient, fderiv_sub_const]
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [Lp.coeFn_add p.1 jetOne.1, smoothJet_fst _ (hf.sub contDiff_const),
      smoothJet_fst _ hf, jetOne_fst] with x h₁ h₂ h₃ h₄
    change (p.1 : Plane → ℝ) x = f x - 1 at h₂
    change (q.1 : Plane → ℝ) x = f x at h₃
    change ((p.1 + jetOne.1 : Lp ℝ 2 diskVolume) : Plane → ℝ) x = q.1 x
    rw [h₁, Pi.add_apply, h₂, h₄, h₃, sub_add_cancel]
  · apply Lp.ext
    filter_upwards [Lp.coeFn_add p.2 jetOne.2, smoothJet_snd _ (hf.sub contDiff_const),
      smoothJet_snd _ hf, jetOne_snd] with x h₁ h₂ h₃ h₄
    change (p.2 : Plane → Plane) x = gradient (fun x => f x - 1) x at h₂
    change (q.2 : Plane → Plane) x = gradient f x at h₃
    change ((p.2 + jetOne.2 : Lp Plane 2 diskVolume) : Plane → Plane) x = q.2 x
    rw [h₁, Pi.add_apply, h₂, h₄, h₃, hgrad, add_zero]

private theorem diskJetEnergy_jetForm (η : Mollifier) (d v : ℝ) (q : DiskJet) :
    diskJetEnergy η d v q =
      jetForm (boundedWeight (pairPotential η d v) (pairPotential_continuous η d v))
        (q + jetOne) (q + jetOne) := by
  rw [jetForm_integral (pairPotential_continuous η d v), diskJetEnergy]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add q.1 jetOne.1, Lp.coeFn_add q.2 jetOne.2, jetOne_fst, jetOne_snd]
    with x h₁ h₂ h₃ h₄
  simp only [Prod.fst_add, Prod.snd_add, h₁, h₂, Pi.add_apply, h₃, h₄, add_zero,
    real_inner_self_eq_norm_sq]
  ring

theorem diskJetEnergy_eq_diskEnergy (η : Mollifier) (d v : ℝ) (q : DiskJet)
    {f : Plane → ℝ} (hq : (q.1 : Plane → ℝ) =ᵐ[diskVolume] fun x => f x - 1)
    (hg : (q.2 : Plane → Plane) =ᵐ[diskVolume] gradient f) :
    diskJetEnergy η d v q = diskEnergy η d v f := by
  rw [diskJetEnergy, diskEnergy]
  apply integral_congr_ae
  filter_upwards [hq, hg] with x hx hy
  rw [hx, hy]
  ring

private theorem diskJetEnergy_core_eq (η : Mollifier) (d v : ℝ) :
    diskJetEnergy η d v '' smoothDiskJets =
      (fun h => diskEnergy η d v (1 + h)) '' smoothDiskVariations := by
  have hgrad (f : Plane → ℝ) : gradient (1 + f) = gradient f := by
    funext x
    apply (InnerProductSpace.toDual ℝ Plane).injective
    simp only [toDual_gradient, show (1 + f : Plane → ℝ) = (fun x => 1 + f x) from rfl,
      fderiv_const_add]
  ext e
  constructor
  · rintro ⟨q, ⟨h, hh, hv, hg⟩, rfl⟩
    refine ⟨h, hh, (diskJetEnergy_eq_diskEnergy η d v q ?_ ?_).symm⟩
    · simpa only [Pi.add_apply, Pi.one_apply, add_sub_cancel_left] using hv
    · simpa only [hgrad] using hg
  · rintro ⟨h, hh, rfl⟩
    let h₁ := (contDiff_infty.mp hh.1) 1
    let q := smoothJet h h₁
    refine ⟨q, ⟨h, hh, smoothJet_fst _ _, smoothJet_snd _ _⟩,
      diskJetEnergy_eq_diskEnergy η d v q ?_ ?_⟩
    · simpa only [Pi.add_apply, Pi.one_apply, add_sub_cancel_left] using smoothJet_fst h h₁
    · simpa only [hgrad] using smoothJet_snd h h₁

private theorem referenceCoupling_eq_of_jet_min (η : Mollifier) (d v : ℝ)
    (q₀ : DiskJet) (hq₀ : q₀ ∈ closure smoothDiskJets) {u : ℝ}
    (henergy₀ : diskJetEnergy η d v q₀ = -u)
    (hmin : ∀ q ∈ closure smoothDiskJets, -u ≤ diskJetEnergy η d v q) :
    referenceCoupling η d v = u := by
  let s := diskJetEnergy η d v '' smoothDiskJets
  have heq : referenceCoupling η d v = -sInf s := by
    unfold referenceCoupling s
    rw [diskJetEnergy_core_eq]
  rw [heq]
  have hbelow : ∀ x ∈ s, -u ≤ x := by
    rintro _ ⟨q, hq, rfl⟩
    exact hmin q (subset_closure hq)
  have hbdd : BddBelow s := ⟨-u, hbelow⟩
  have hcont : Continuous (diskJetEnergy η d v) := by
    let W := boundedWeight (pairPotential η d v) (pairPotential_continuous η d v)
    have he : diskJetEnergy η d v = fun q => jetForm W (q + jetOne) (q + jetOne) :=
      funext (diskJetEnergy_jetForm η d v)
    rw [he]
    have ha : Continuous (fun q : DiskJet => q + jetOne) :=
      continuous_id.add continuous_const
    change Continuous ((fun r : DiskJet × DiskJet => jetForm W r.1 r.2) ∘
      (fun q : DiskJet => (q + jetOne, q + jetOne)))
    exact (continuous_jetForm W).comp (ha.prodMk ha)
  have hcl₀ : diskJetEnergy η d v q₀ ∈ closure s :=
    map_mem_closure hcont hq₀ (fun q hq => ⟨q, hq, rfl⟩)
  have hcl : -u ∈ closure s := henergy₀ ▸ hcl₀
  have hne : s.Nonempty := by
    by_contra hn
    have he := not_nonempty_iff_eq_empty.mp hn
    simp only [he, closure_empty, Set.mem_empty_iff_false] at hcl
  have hle : -u ≤ sInf s := le_csInf hne hbelow
  have hge : sInf s ≤ -u :=
    closure_minimal (fun _ hx => csInf_le hbdd hx) isClosed_Ici hcl
  rw [le_antisymm hge hle, neg_neg]

/-- A positive smooth solution with boundary value one attains the reference energy, uniquely. -/
theorem disk_minimum_of_solution (η : Mollifier) (d v : ℝ) {χ : Plane → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hb : ∀ x : Plane, ‖x‖ = 1 → χ x = 1)
    {m : ℝ} (hm : 0 < m) (hpos : ∀ x : Plane, ‖x‖ < 1 → m ≤ χ x)
    (heq : ∀ x : Plane, ‖x‖ < 1 → Δ χ x + pairPotential η d v x * χ x = 0) :
    let u := ∫ x, pairPotential η d v x * χ x ∂diskVolume
    referenceCoupling η d v = u ∧ diskEnergy η d v χ = -u ∧
      ∃ q₀ ∈ closure smoothDiskJets,
        (q₀.1 : Plane → ℝ) =ᵐ[diskVolume] (fun x => χ x - 1) ∧
        (q₀.2 : Plane → Plane) =ᵐ[diskVolume] gradient χ ∧
        diskJetEnergy η d v q₀ = -u ∧
        ∀ q ∈ closure smoothDiskJets,
          -u ≤ diskJetEnergy η d v q ∧ (diskJetEnergy η d v q = -u → q = q₀) := by
  let w := pairPotential η d v
  let hw := pairPotential_continuous η d v
  let W := boundedWeight w hw
  let u := ∫ x, w x * χ x ∂diskVolume
  let hχ₁ := (contDiff_infty.mp hχ) 1
  let q₀ := smoothJet (fun x => χ x - 1) (hχ₁.sub contDiff_const)
  let p := smoothJet χ hχ₁
  have hp : q₀ + jetOne = p := smoothJet_sub_one_add χ hχ₁
  have hq₀ : q₀ ∈ closure smoothDiskJets :=
    smoothJet_mem_closure (hχ.sub contDiff_const) fun x hx => sub_eq_zero.mpr (hb x hx)
  obtain ⟨c, hc, hco⟩ := jetCoercive hw hχ hm hpos heq
  have hstat (q : DiskJet) (hq : q ∈ closure smoothDiskJets) : jetForm W p q = 0 :=
    jetStationary hw hχ heq q hq
  have hflux : jetForm W p jetOne = -u := by
    rw [jetForm_integral hw, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [smoothJet_fst χ hχ₁, jetOne_fst, jetOne_snd] with x hx h₁ h₂
    change p.1 x = χ x at hx
    rw [hx, h₁, h₂, inner_zero_right, mul_one, zero_sub]
  have henergy (q : DiskJet) (hq : q ∈ closure smoothDiskJets) :
      diskJetEnergy η d v q = -u + jetForm W (q - q₀) (q - q₀) := by
    have he : q + jetOne = p + (q - q₀) := by rw [← hp]; abel
    rw [diskJetEnergy_jetForm, he]
    change jetForm W (p + (q - q₀)) (p + (q - q₀)) = _
    have hp₀ : jetForm W p p = -u := by
      calc
        jetForm W p p = jetForm W p (q₀ + jetOne) := congrArg (jetForm W p) hp.symm
        _ = _ := by rw [jetForm_add_right, hstat q₀ hq₀, hflux, zero_add]
    rw [jetForm_add_right, jetForm_symm hw (p + (q - q₀)) p, jetForm_add_right,
      jetForm_symm hw (p + (q - q₀)) (q - q₀), jetForm_add_right,
      jetForm_symm hw (q - q₀) p, hstat (q - q₀) (sub_mem_diskClosure hq hq₀),
      hp₀]
    abel
  have hmin (q : DiskJet) (hq : q ∈ closure smoothDiskJets) :
      -u ≤ diskJetEnergy η d v q ∧ (diskJetEnergy η d v q = -u → q = q₀) := by
    have h := hco (q - q₀) (sub_mem_diskClosure hq hq₀)
    rw [henergy q hq]
    constructor
    · exact le_add_of_nonneg_right ((mul_nonneg hc.le (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans h)
    · intro he
      have hz : jetForm W (q - q₀) (q - q₀) = 0 := by linarith only [he]
      rw [hz] at h
      have hh := nonpos_of_mul_nonpos_right h hc
      have h₁ : ‖(q - q₀).1‖ = 0 := by nlinarith only [hh, norm_nonneg (q - q₀).1, sq_nonneg ‖(q - q₀).2‖]
      have h₂ : ‖(q - q₀).2‖ = 0 := by nlinarith only [hh, norm_nonneg (q - q₀).2, sq_nonneg ‖(q - q₀).1‖]
      exact sub_eq_zero.mp (Prod.ext (norm_eq_zero.mp h₁) (norm_eq_zero.mp h₂))
  have henergy₀ : diskJetEnergy η d v q₀ = -u := by
    rw [henergy q₀ hq₀, sub_self]
    simp only [jetForm, Prod.fst_zero, Prod.snd_zero, inner_zero_right, sub_zero, add_zero]
  have hinf : referenceCoupling η d v = u :=
    referenceCoupling_eq_of_jet_min η d v q₀ hq₀ henergy₀ (fun q hq => (hmin q hq).1)
  have h₁ := smoothJet_fst (fun x => χ x - 1) (hχ₁.sub contDiff_const)
  have h₂ : (q₀.2 : Plane → Plane) =ᵐ[diskVolume] gradient χ := by
    have hg : gradient (fun x => χ x - 1) = gradient χ := by
      funext x
      apply (InnerProductSpace.toDual ℝ Plane).injective
      simp only [toDual_gradient, fderiv_sub_const]
    rw [← hg]
    exact smoothJet_snd _ _
  exact ⟨hinf, (diskJetEnergy_eq_diskEnergy η d v q₀ h₁ h₂).symm.trans henergy₀,
    q₀, hq₀, h₁, h₂, henergy₀, hmin⟩

end

end KPZ.DiskProblem
