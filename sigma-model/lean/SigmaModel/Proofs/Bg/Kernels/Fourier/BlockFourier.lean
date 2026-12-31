module

public import SigmaModel.Proofs.Bg.Kernels.Fourier.TorusFourier
public import SigmaModel.Statements.Bg.Kernels.BlockFourier
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Fundamental digits and block Fourier formulas

Proves `GridDigits`, `BlockFourier` and `AliasReindex`.
See L804–L832, L6652–L6654 and L6672–L6677.
-/

public section

open scoped BigOperators Matrix

namespace SigmaModel.Bg

private theorem periodic_int {F : (Fin 2 → ℂ) → ℂ} (hF : MomentumPeriodic F)
    (μ : Fin 2) (n : ℤ) :
    ∀ p, F (Function.update p μ (p μ + (2 * Real.pi : ℝ) * (n : ℂ))) = F p := by
  induction n using Int.induction_on with
  | zero => intro p; simp
  | succ n ih =>
    intro p
    have := hF μ (Function.update p μ (p μ + (2 * Real.pi : ℝ) * ((n : ℤ) : ℂ)))
    rw [ih p] at this
    rw [← this]
    simp only [Function.update_self, Function.update_idem]
    congr 2; push_cast; ring
  | pred n ih =>
    intro p
    have := hF μ (Function.update p μ
      (p μ + (2 * Real.pi : ℝ) * ((-(n : ℤ) - 1 : ℤ) : ℂ)))
    rw [← this]
    simp only [Function.update_self, Function.update_idem]
    rw [← ih p]
    congr 2; push_cast; ring

private theorem periodic_vec {F : (Fin 2 → ℂ) → ℂ} (hF : MomentumPeriodic F)
    (p : Fin 2 → ℂ) (n : Lattice) :
    F (fun μ => p μ + (2 * Real.pi : ℝ) * (n μ : ℂ)) = F p := by
  have h1 := periodic_int hF 0 (n 0) p
  have h2 := periodic_int hF 1 (n 1) (Function.update p 0 (p 0 + (2 * Real.pi : ℝ) * (n 0 : ℂ)))
  rw [h1] at h2
  rw [← h2]
  congr 1; ext μ; fin_cases μ <;> simp

theorem AliasReindex.proof : AliasReindex.Stmt := by
  intro W A A' hW hA hA' F hF p m
  set M : Matrix (Fin 2) (Fin 2) ℂ := Wᵀ.map (fun z : ℤ => (z : ℂ)) with hM
  have hdet : IsUnit M.det := by
    have h1 : M.det = ((Wᵀ.det : ℤ) : ℂ) := (Int.cast_det (R := ℂ) Wᵀ).symm
    rw [h1, Matrix.det_transpose]
    exact isUnit_iff_ne_zero.2 (by exact_mod_cast hW)
  -- the alias momentum of `l + Wᵀ n` is a full period away
  have hper : ∀ (l n : Lattice),
      F (aliasMomentum W p (Wᵀ *ᵥ n + l)) = F (aliasMomentum W p l) := by
    intro l n
    rw [← periodic_vec hF (aliasMomentum W p l) n]
    congr 1
    have hc : (fun μ => ((Wᵀ *ᵥ n) μ : ℂ)) = M *ᵥ fun μ => (n μ : ℂ) := by
      ext μ
      simp [hM, Matrix.mulVec, dotProduct]
    have : (fun μ => p μ + (2 * Real.pi : ℝ) * (((Wᵀ *ᵥ n + l) μ : ℤ) : ℂ)) =
        (fun μ => p μ + (2 * Real.pi : ℝ) * (l μ : ℂ)) +
          ((2 * Real.pi : ℝ) : ℂ) • (M *ᵥ fun μ => (n μ : ℂ)) := by
      rw [← hc]; ext μ; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    unfold aliasMomentum
    rw [this, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    ext μ; simp
  -- the digit of `l + m`
  let eA := Equiv.ofBijective _ hA
  let eA' := Equiv.ofBijective _ hA'
  have hd : ∀ z : Lattice, z = Wᵀ *ᵥ (eA'.symm z).2 + ((eA'.symm z).1 : Lattice) :=
    fun z => (eA'.apply_symm_apply z).symm
  have hterm : ∀ l : A,
      F (aliasMomentum W (fun μ => p μ + (2 * Real.pi : ℝ) * (m μ : ℂ)) l) =
      F (aliasMomentum W p ((eA'.symm ((l : Lattice) + m)).1 : Lattice)) := by
    intro l
    rw [← hper _ (eA'.symm ((l : Lattice) + m)).2, ← hd]
    congr 1
    unfold aliasMomentum
    congr 1; ext μ; simp only [Pi.add_apply]; push_cast; ring
  rw [Finset.sum_congr rfl fun l _ => hterm l]
  refine Function.Bijective.sum_comp (e := fun l : A => (eA'.symm ((l : Lattice) + m)).1) ⟨?_, ?_⟩
    (fun l : A' => F (aliasMomentum W p l))
  · intro l l' h
    have h1 := hd ((l : Lattice) + m)
    have h2 := hd ((l' : Lattice) + m)
    simp only at h
    rw [h] at h1
    have h3 : eA (l, (eA'.symm ((l' : Lattice) + m)).2) =
        eA (l', (eA'.symm ((l : Lattice) + m)).2) := by
      change Wᵀ *ᵥ _ + (l : Lattice) = Wᵀ *ᵥ _ + (l' : Lattice)
      have : (l : Lattice) - l' = Wᵀ *ᵥ (eA'.symm ((l : Lattice) + m)).2 -
          Wᵀ *ᵥ (eA'.symm ((l' : Lattice) + m)).2 := by
        have := congrArg₂ (· - ·) h1 h2
        simpa using this
      rw [sub_eq_sub_iff_add_eq_add] at this
      rw [add_comm, this, add_comm]
    exact congrArg Prod.fst (eA.injective h3)
  · intro l'
    obtain ⟨⟨l, n⟩, hl⟩ := hA.2 ((l' : Lattice) - m)
    have hl : Wᵀ *ᵥ n + (l : Lattice) = (l' : Lattice) - m := hl
    refine ⟨l, ?_⟩
    have : eA' (l', -n) = (l : Lattice) + m := by
      change Wᵀ *ᵥ (-n) + (l' : Lattice) = _
      have h1 : (l' : Lattice) = Wᵀ *ᵥ n + (l : Lattice) + m := by rw [hl, sub_add_cancel]
      rw [Matrix.mulVec_neg, h1]; abel
    simp only [← this, Equiv.symm_apply_apply]

private theorem grid_index (W : Matrix (Fin 2) (Fin 2) ℤ) (hW : W.det ≠ 0) :
    ((LinearMap.range W.toLin').toAddSubgroup).index = W.det.natAbs := by
  let f := W.toLin'
  let b := Pi.basisFun ℤ (Fin 2)
  have hi : Function.Injective f := by
    intro x y h
    exact Matrix.mulVec_injective_of_det_ne_zero hW h
  let e : Lattice ≃ₗ[ℤ] f.range := LinearEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hi (congrArg Subtype.val h), fun y => by
      obtain ⟨x, hx⟩ := y.property
      exact ⟨x, Subtype.ext hx⟩⟩
  rw [AddSubgroup.index_eq_natAbs_det b _ (b.map e)]
  have hcol (i : Fin 2) : (↑((b.map e) i) : Lattice) = Wᵀ i := by
    change f (b i) = Wᵀ i
    simp only [f, b, Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]
    rfl
  simp_rw [hcol]
  rw [Pi.basisFun_det_apply]
  change Wᵀ.det.natAbs = W.det.natAbs
  rw [Matrix.det_transpose]

private theorem grid_quotient_eq (W : Matrix (Fin 2) (Fin 2) ℤ) (x y : Lattice) :
    let N := (LinearMap.range W.toLin').toAddSubgroup
    (QuotientAddGroup.mk x : Lattice ⧸ N) = QuotientAddGroup.mk y ↔
      ∃ n : Lattice, W *ᵥ n = x - y := by
  dsimp only
  rw [QuotientAddGroup.eq_iff_sub_mem]
  rfl

private theorem digits_iff_quotient (W : Matrix (Fin 2) (Fin 2) ℤ) (hW : W.det ≠ 0)
    (D : Finset Lattice) :
    let N := (LinearMap.range W.toLin').toAddSubgroup
    IsDigitSet W D ↔
      Function.Bijective (fun x : D => (QuotientAddGroup.mk x.val : Lattice ⧸ N)) := by
  let N := (LinearMap.range W.toLin').toAddSubgroup
  let q : Lattice → Lattice ⧸ N := QuotientAddGroup.mk
  change IsDigitSet W D ↔ Function.Bijective (fun x : D => q x.val)
  constructor
  · intro hD
    constructor
    · intro x y h
      obtain ⟨n, hn⟩ := (grid_quotient_eq W x.val y.val).mp h
      have he : W *ᵥ n + y.val = W *ᵥ (0 : Lattice) + x.val := by
        simp [hn]
      exact congrArg Prod.fst (hD.1 (a₁ := (y, n)) (a₂ := (x, 0)) he).symm
    · intro t
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective (s := N) t
      obtain ⟨⟨x, n⟩, hn⟩ := hD.2 z
      refine ⟨x, (grid_quotient_eq W z x.val).mpr ⟨n, ?_⟩ |>.symm⟩
      exact eq_sub_of_add_eq hn
  · intro hq
    constructor
    · rintro ⟨x, n⟩ ⟨y, m⟩ h
      change W *ᵥ n + x.val = W *ᵥ m + y.val at h
      have hxy := hq.1 ((grid_quotient_eq W x.val y.val).mpr ⟨m - n, by
        rw [Matrix.mulVec_sub, sub_eq_sub_iff_add_eq_add]
        simpa only [add_comm] using h.symm⟩)
      subst y
      exact Prod.ext rfl (Matrix.mulVec_injective_of_det_ne_zero hW (add_right_cancel h))
    · intro z
      obtain ⟨x, hx⟩ := hq.2 (q z)
      obtain ⟨n, hn⟩ := (grid_quotient_eq W z x.val).mp hx.symm
      exact ⟨(x, n), by change W *ᵥ n + x.val = z; rw [hn, sub_add_cancel]⟩

theorem GridDigits.proof : GridDigits.Stmt := by
  classical
  intro W hW
  let N := (LinearMap.range W.toLin').toAddSubgroup
  let q : Lattice → Lattice ⧸ N := QuotientAddGroup.mk
  have hindex : Nat.card (Lattice ⧸ N) = W.det.natAbs := grid_index W hW
  have : Finite (Lattice ⧸ N) :=
    Nat.finite_of_card_ne_zero (hindex ▸ Int.natAbs_ne_zero.mpr hW)
  let _ := Fintype.ofFinite (Lattice ⧸ N)
  let s := Function.surjInv (QuotientAddGroup.mk_surjective (s := N))
  have hs (t : Lattice ⧸ N) : q (s t) = t :=
    Function.surjInv_eq (QuotientAddGroup.mk_surjective (s := N)) t
  constructor
  · let D := Finset.univ.image s
    refine ⟨D, (digits_iff_quotient W hW D).mpr ⟨?_, ?_⟩⟩
    · intro x y h
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp x.property
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp y.property
      change q x.val = q y.val at h
      rw [← ha, ← hb, hs, hs] at h
      exact Subtype.ext (ha.symm.trans (h ▸ hb))
    · intro t
      exact ⟨⟨s t, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩, hs t⟩
  · intro D hD
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← hindex]
    exact Nat.card_congr (Equiv.ofBijective _ ((digits_iff_quotient W hW D).mp hD))

private abbrev cm (W : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  W.map (fun z : ℤ => (z : ℂ))

private theorem cm_unit (W : Matrix (Fin 2) (Fin 2) ℤ) (hW : W.det ≠ 0) :
    IsUnit (cm W).det := by
  change IsUnit (W.map (fun z : ℤ => (z : ℂ))).det
  rw [← Int.cast_det]
  exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hW)

private abbrev castSite (z : Lattice) : Fin 2 → ℂ := fun i => (z i : ℂ)

private noncomputable abbrev period : ℂ := ((2 * Real.pi : ℝ) : ℂ)

private theorem castSite_mulVec (W : Matrix (Fin 2) (Fin 2) ℤ) (z : Lattice) :
    castSite (W *ᵥ z) = cm W *ᵥ castSite z := by
  ext i
  simp [Matrix.mulVec, dotProduct, cm, castSite]

private theorem wave_add_site (p : Fin 2 → ℂ) (x y : Lattice) :
    latticeWave p (x + y) = latticeWave p x * latticeWave p y := by
  simp only [latticeWave, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib,
    Complex.exp_add]

private theorem wave_add_momentum (p q : Fin 2 → ℂ) (x : Lattice) :
    latticeWave (p + q) x = latticeWave p x * latticeWave q x := by
  simp only [latticeWave, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]

private theorem wave_zero_site (p : Fin 2 → ℂ) : latticeWave p 0 = 1 := by
  simp [latticeWave]

private theorem wave_period (z x : Lattice) : latticeWave (period • castSite z) x = 1 := by
  unfold latticeWave
  convert Complex.exp_int_mul_two_pi_mul_I (∑ i, z i * x i) using 2
  push_cast
  simp only [Pi.smul_apply, smul_eq_mul, castSite, Fin.sum_univ_two]
  ring

private theorem wave_periodic (x : Lattice) : MomentumPeriodic (fun p => latticeWave p x) := by
  intro i p
  have h : Function.update p i (p i + period) = p + period • castSite (Pi.single i 1) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  change latticeWave (Function.update p i (p i + period)) x = latticeWave p x
  rw [h, wave_add_momentum, wave_period, mul_one]

private theorem alias_split (W : Matrix (Fin 2) (Fin 2) ℤ) (p : Fin 2 → ℂ) (l : Lattice) :
    aliasMomentum W p l = aliasMomentum W p 0 + aliasMomentum W 0 l := by
  unfold aliasMomentum
  change (cm Wᵀ)⁻¹ *ᵥ (p + period • castSite l) = _
  rw [Matrix.mulVec_add]
  congr 1 <;> congr 1 <;> ext i <;> simp

private theorem alias_phase (W : Matrix (Fin 2) (Fin 2) ℤ) (l z : Lattice) :
    latticeWave (aliasMomentum W 0 l) z =
      Complex.exp (Complex.I * (period * (((cm W)⁻¹ *ᵥ castSite z) ⬝ᵥ castSite l))) := by
  have h : aliasMomentum W 0 l = period • ((cm Wᵀ)⁻¹ *ᵥ castSite l) := by
    unfold aliasMomentum
    change (cm Wᵀ)⁻¹ *ᵥ (0 + period • castSite l) = _
    rw [zero_add, Matrix.mulVec_smul]
  rw [h, latticeWave]
  congr 1
  have ht : (cm Wᵀ)⁻¹ = ((cm W)⁻¹)ᵀ := by
    rw [Matrix.transpose_nonsing_inv]
    rfl
  change Complex.I * ((period • ((cm Wᵀ)⁻¹ *ᵥ castSite l)) ⬝ᵥ castSite z) = _
  rw [ht, smul_dotProduct, dotProduct_comm (((cm W)⁻¹)ᵀ *ᵥ castSite l),
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rfl

private theorem alias_shift (W : Matrix (Fin 2) (Fin 2) ℤ)
    (p : Fin 2 → ℂ) (l n : Lattice) :
    aliasMomentum W (fun i => p i + period * (n i : ℂ)) l =
      aliasMomentum W p l + aliasMomentum W 0 n := by
  have he : (fun i => p i + period * (n i : ℂ) + period * (l i : ℂ)) =
      (fun i => p i + period * (l i : ℂ)) + (fun i => (0 : ℂ) + period * (n i : ℂ)) := by
    ext i
    simp only [Pi.add_apply, zero_add]
    abel
  unfold aliasMomentum
  rw [he, Matrix.mulVec_add]
  rfl

private theorem alias_separates (W : Matrix (Fin 2) (Fin 2) ℤ) (hW : W.det ≠ 0)
    (z : Lattice) (h : ∀ n : Lattice, latticeWave (aliasMomentum W 0 n) z = 1) :
    ∃ n : Lattice, W *ᵥ n = z := by
  have hc : ∀ i : Fin 2, ∃ n : ℤ, ((cm W)⁻¹ *ᵥ castSite z) i = (n : ℂ) := by
    intro i
    have hs : castSite (Pi.single i 1) = Pi.single i 1 := by
      ext j
      by_cases hj : j = i <;> simp [castSite, hj, Pi.single_eq_of_ne]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (by
      simpa only [alias_phase, hs, dotProduct_single_one] using h (Pi.single i 1))
    refine ⟨n, ?_⟩
    have hp : period ≠ 0 := by
      change ((2 * Real.pi : ℝ) : ℂ) ≠ 0
      exact_mod_cast (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero)
    apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hp)
    simp only [period, Complex.ofReal_mul, Complex.ofReal_ofNat] at hn ⊢
    linear_combination hn
  choose n hn using hc
  refine ⟨n, ?_⟩
  have he : (cm W)⁻¹ *ᵥ castSite z = castSite n := funext hn
  have hz : castSite (W *ᵥ n) = castSite z := by
    rw [castSite_mulVec, ← he, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (cm_unit W hW),
      Matrix.one_mulVec]
  funext i
  exact_mod_cast congrFun hz i

private theorem alias_orthogonal (W : Matrix (Fin 2) (Fin 2) ℤ) (hW : W.det ≠ 0)
    (D A : Finset Lattice) (hD : IsDigitSet W D) (hA : IsDigitSet Wᵀ A)
    (p : Fin 2 → ℂ) (x y : D) : by classical exact
    (∑ l : A, latticeWave (aliasMomentum W p l) (x.val - y.val)) =
      if x = y then (A.card : ℂ) else 0 := by
  classical
  by_cases hxy : x = y
  · subst y
    simp [wave_zero_site]
  rw [ite_eq_right hxy]
  let z : Lattice := x.val - y.val
  let s : ℂ := ∑ l : A, latticeWave (aliasMomentum W p l) z
  change s = 0
  by_contra hs
  have h (n : Lattice) : latticeWave (aliasMomentum W 0 n) z = 1 := by
    have he := AliasReindex.proof W A A hW hA hA (fun q => latticeWave q z)
      (wave_periodic z) p n
    simp only [alias_shift, wave_add_momentum, ← Finset.sum_mul] at he
    exact mul_left_cancel₀ hs (he.trans (mul_one s).symm)
  obtain ⟨n, hn⟩ := alias_separates W hW z h
  have he : W *ᵥ n + y.val = W *ᵥ (0 : Lattice) + x.val := by
    rw [hn]
    simp [z]
  exact hxy (congrArg Prod.fst (hD.1 (a₁ := (y, n)) (a₂ := (x, 0)) he).symm)

private theorem alias_mulVec (W : Matrix (Fin 2) (Fin 2) ℤ) (hW : W.det ≠ 0)
    (p : Fin 2 → ℂ) (l : Lattice) :
    cm Wᵀ *ᵥ aliasMomentum W p l = p + period • castSite l := by
  have hWt : Wᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  change cm Wᵀ *ᵥ ((cm Wᵀ)⁻¹ *ᵥ _) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (cm_unit _ hWt), Matrix.one_mulVec]
  rfl

private theorem alias_coarse_wave (W : Matrix (Fin 2) (Fin 2) ℤ) (hW : W.det ≠ 0)
    (p : Fin 2 → ℂ) (l Y : Lattice) :
    latticeWave (aliasMomentum W p l) (W *ᵥ Y) = latticeWave p Y := by
  have ht : (cm W)ᵀ = cm Wᵀ := rfl
  calc
    _ = latticeWave (p + period • castSite l) Y := by
      unfold latticeWave
      change Complex.exp (Complex.I * (aliasMomentum W p l ⬝ᵥ castSite (W *ᵥ Y))) =
        Complex.exp (Complex.I * ((p + period • castSite l) ⬝ᵥ castSite Y))
      rw [castSite_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ht,
        alias_mulVec W hW]
    _ = _ := by rw [wave_add_momentum, wave_period, mul_one]

private theorem wave_neg_sub (p : Fin 2 → ℂ) (x y : Lattice) :
    latticeWave p x * latticeWave (-p) y = latticeWave p (x - y) := by
  rw [latticeWave, latticeWave, ← Complex.exp_add, latticeWave]
  congr 1
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Pi.sub_apply, Int.cast_sub,
    mul_sub, Finset.sum_sub_distrib, mul_neg]
  ring

private theorem alias_real (W : Matrix (Fin 2) (Fin 2) ℤ) (hW : W.det ≠ 0)
    (p : Fin 2 → ℂ) (hp : ∀ i, (p i).im = 0) (l : Lattice) :
    ∀ i, (aliasMomentum W p l i).im = 0 := by
  have hWt : Wᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  let k := aliasMomentum W p l
  have he := alias_mulVec W hW p l
  have hc (i : Fin 2) : star (p i) = p i := Complex.conj_eq_iff_im.mpr (hp i)
  have hperiod : star period = period := Complex.conj_ofReal _
  have hstar : cm Wᵀ *ᵥ (fun i => star (k i)) = cm Wᵀ *ᵥ k := by
    have hs := congrArg (fun v : Fin 2 → ℂ => fun i => star (v i)) he
    rw [he]
    ext i
    have hsi := congrFun hs i
    simpa only [cm, Matrix.mulVec, dotProduct, Matrix.map_apply, star_sum, star_mul,
      star_intCast, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add,
      hperiod, hc, castSite, mul_comm] using hsi
  have hk := Matrix.mulVec_injective_of_det_ne_zero
    (isUnit_iff_ne_zero.mp (cm_unit _ hWt)) hstar
  exact fun i => Complex.conj_eq_iff_im.mp (congrFun hk i)

private theorem wave_star (p : Fin 2 → ℂ) (hp : ∀ i, (p i).im = 0) (x : Lattice) :
    star (latticeWave p x) = latticeWave (-p) x := by
  have hc (i : Fin 2) : (starRingEnd ℂ) (p i) = p i :=
    Complex.conj_eq_iff_im.mpr (hp i)
  simp only [latticeWave, Complex.star_def, ← Complex.exp_conj, map_mul, map_sum,
    map_intCast, Complex.conj_I, hc, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]

private theorem wave_norm (p : Fin 2 → ℂ) (hp : ∀ i, (p i).im = 0) (x : Lattice) :
    ‖latticeWave p x‖ = 1 := by
  have he := Complex.mul_conj' (latticeWave p x)
  rw [starRingEnd_apply, wave_star p hp, wave_neg_sub, sub_self, wave_zero_site] at he
  have hr : ‖latticeWave p x‖ ^ 2 = 1 :=
    Complex.ofReal_injective (by simpa only [Complex.ofReal_pow, Complex.ofReal_one] using he.symm)
  nlinarith [norm_nonneg (latticeWave p x)]

private theorem alias_zero_symm (W : Matrix (Fin 2) (Fin 2) ℤ) (l z : Lattice) :
    latticeWave (aliasMomentum W 0 l) z = latticeWave (aliasMomentum Wᵀ 0 z) l := by
  rw [alias_phase]
  unfold latticeWave aliasMomentum
  rw [Matrix.transpose_transpose]
  change _ = Complex.exp (Complex.I *
    (((cm W)⁻¹ *ᵥ (0 + period • castSite z)) ⬝ᵥ castSite l))
  rw [zero_add, Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul]

private theorem alias_zero_sub (W : Matrix (Fin 2) (Fin 2) ℤ) (l m : Lattice) :
    aliasMomentum W 0 (l - m) = aliasMomentum W 0 l - aliasMomentum W 0 m := by
  have he : castSite (l - m) = castSite l - castSite m := by
    ext i
    simp [castSite]
  change (cm Wᵀ)⁻¹ *ᵥ (0 + period • castSite (l - m)) =
    (cm Wᵀ)⁻¹ *ᵥ (0 + period • castSite l) - (cm Wᵀ)⁻¹ *ᵥ (0 + period • castSite m)
  simp only [zero_add, he, smul_sub, Matrix.mulVec_sub]

private theorem wave_sub_momentum (p q : Fin 2 → ℂ) (x : Lattice) :
    latticeWave p x * latticeWave (-q) x = latticeWave (p - q) x := by
  rw [sub_eq_add_neg, wave_add_momentum]

private theorem alias_row_gram (W : Matrix (Fin 2) (Fin 2) ℤ) (hW : W.det ≠ 0)
    (D A : Finset Lattice) (hD : IsDigitSet W D) (hA : IsDigitSet Wᵀ A) (x y : D) :
    by classical exact
      (∑ l : A, latticeWave (aliasMomentum W 0 l) x.val *
        star (latticeWave (aliasMomentum W 0 l) y.val)) =
        if x = y then (A.card : ℂ) else 0 := by
  classical
  simp_rw [wave_star _ (alias_real W hW 0 (fun _ => rfl) _), wave_neg_sub]
  exact alias_orthogonal W hW D A hD hA 0 x y

private theorem alias_column_gram (W : Matrix (Fin 2) (Fin 2) ℤ) (hW : W.det ≠ 0)
    (D A : Finset Lattice) (hD : IsDigitSet W D) (hA : IsDigitSet Wᵀ A) (l m : A) :
    by classical exact
      (∑ x : D, latticeWave (aliasMomentum W 0 l) x.val *
        star (latticeWave (aliasMomentum W 0 m) x.val)) =
        if l = m then (D.card : ℂ) else 0 := by
  classical
  simp_rw [wave_star _ (alias_real W hW 0 (fun _ => rfl) _), wave_sub_momentum,
    ← alias_zero_sub, alias_zero_symm W]
  exact alias_orthogonal Wᵀ (by rwa [Matrix.det_transpose]) A D hA
    (by simpa only [Matrix.transpose_transpose]) 0 l m

private theorem block_parseval_real (W : Matrix (Fin 2) (Fin 2) ℤ) (hW : W.det ≠ 0)
    (D A : Finset Lattice) (hD : IsDigitSet W D) (hA : IsDigitSet Wᵀ A)
    (p : Fin 2 → ℂ) (hp : ∀ i, (p i).im = 0) (u : A → ℂ) :
    (∑ x : D, ‖∑ l : A, u l * latticeWave (aliasMomentum W p l) x.val‖ ^ 2) =
      (D.card : ℝ) * ∑ l : A, ‖u l‖ ^ 2 := by
  classical
  have he (x : D) (l : A) :
      u l * latticeWave (aliasMomentum W p l) x.val =
        latticeWave (aliasMomentum W p 0) x.val *
          (u l * latticeWave (aliasMomentum W 0 l) x.val) := by
    rw [alias_split, wave_add_momentum]
    ac_rfl
  simp_rw [he, ← Finset.mul_sum, norm_mul, wave_norm _ (alias_real W hW p hp 0), one_mul]
  apply TorusFourier.sum_norm_sq_of_orthogonal
  intro l m
  simpa only [Complex.ofReal_natCast] using alias_column_gram W hW D A hD hA l m

private theorem block_parseval_tilt (W : Matrix (Fin 2) (Fin 2) ℤ) (hW : W.det ≠ 0)
    (D A : Finset Lattice) (hD : IsDigitSet W D) (hA : IsDigitSet Wᵀ A)
    (hcard : D.card = A.card) (p : Fin 2 → ℂ) (u : D → ℂ) :
    (∑ l : A, ‖∑ x : D, u x * latticeWave (aliasMomentum W p l) x.val‖ ^ 2) =
      (D.card : ℝ) * ∑ x : D, ‖u x * latticeWave (aliasMomentum W p 0) x.val‖ ^ 2 := by
  classical
  have he (x : D) (l : A) :
      u x * latticeWave (aliasMomentum W p l) x.val =
        (u x * latticeWave (aliasMomentum W p 0) x.val) *
          latticeWave (aliasMomentum W 0 l) x.val := by
    rw [alias_split, wave_add_momentum, mul_assoc]
  simp_rw [he]
  rw [hcard]
  apply TorusFourier.sum_norm_sq_of_orthogonal
  intro x y
  simpa only [Complex.ofReal_natCast] using alias_row_gram W hW D A hD hA x y

private theorem block_forward (W : Matrix (Fin 2) (Fin 2) ℤ) (hW : W.det ≠ 0)
    (D : Finset Lattice) (p : Fin 2 → ℂ) (w : D → ℝ) (l Y : Lattice) :
    (∑ x : D, (w x : ℂ) * latticeWave (aliasMomentum W p l) (W *ᵥ Y + x.val)) =
      blockAmplitude D w (aliasMomentum W p l) * latticeWave p Y := by
  unfold blockAmplitude
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [wave_add_site, alias_coarse_wave W hW, mul_left_comm (w x : ℂ), mul_comm, mul_assoc]

private theorem block_adjoint (W : Matrix (Fin 2) (Fin 2) ℤ) (hW : W.det ≠ 0)
    (D A : Finset Lattice) (hD : IsDigitSet W D) (hA : IsDigitSet Wᵀ A)
    (hpos : 0 < D.card) (hcard : D.card = A.card)
    (p : Fin 2 → ℂ) (w : D → ℝ) (Y : Lattice) (x : D) :
    (w x : ℂ) * latticeWave p Y = (D.card : ℂ)⁻¹ * ∑ l : A,
      blockAmplitude D w (-aliasMomentum W p l) *
        latticeWave (aliasMomentum W p l) (W *ᵥ Y + x.val) := by
  classical
  have he (l : A) (y : D) :
      ((w y : ℂ) * latticeWave (-aliasMomentum W p l) y.val) *
        latticeWave (aliasMomentum W p l) (W *ᵥ Y + x.val) =
      ((w y : ℂ) * latticeWave p Y) * latticeWave (aliasMomentum W p l) (x.val - y.val) := by
    rw [wave_add_site, alias_coarse_wave W hW, ← wave_neg_sub]
    ac_rfl
  unfold blockAmplitude
  simp_rw [Finset.sum_mul, he]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, alias_orthogonal W hW D A hD hA, ← hcard, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hc : (D.card : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [mul_comm ((w x : ℂ) * latticeWave p Y), ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

theorem BlockFourier.proof : BlockFourier.Stmt := by
  classical
  intro W D A hW hD hA
  have hcD := (GridDigits.proof W hW).2 D hD
  have hcA := (GridDigits.proof Wᵀ (by rwa [Matrix.det_transpose])).2 A hA
  rw [Matrix.det_transpose] at hcA
  have hpos : 0 < D.card := hcD ▸ Int.natAbs_pos.mpr hW
  have hcard : D.card = A.card := hcD.trans hcA.symm
  refine ⟨hpos, hcard, fun p => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro x y
    simpa only [← hcard] using alias_orthogonal W hW D A hD hA p x y
  · exact block_parseval_real W hW D A hD hA p
  · exact block_parseval_tilt W hW D A hD hA hcard p
  · intro w
    exact ⟨fun l => block_forward W hW D p w l.val, block_adjoint W hW D A hD hA hpos hcard p w⟩

end SigmaModel.Bg
