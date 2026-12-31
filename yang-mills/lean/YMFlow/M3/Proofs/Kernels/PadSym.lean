module

public import YMFlow.M3.Proofs.Kernels.PadInv

/-!
# l.kernels, helper: the symbols of kernels on links and points

Quasi-periodicity of `symU f` (the displacements of a pair of types lie in one coset of `ℤ⁴`), hence the hypotheses
`Good` of the lattice calculus for the entries of `ĝ`; evenness, symmetry and commutation of `symU f` from those of
the kernel. `PD`: the data of the kernel `p` of `𝒫 ⊕ 𝒟*𝒟` in transport frames used below.
-/

@[expose] public section

noncomputable section

open Set Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {N : ℕ}

/-! ## Quasi-periodicity -/

/-- The signs of the types under the shift `2πe_b`. -/
def sgO (b : Dir) (o : Option Dir) : ℂ := if o = some b then -1 else 1

/-- The signs of the index. -/
def sgU (b : Dir) (p : Ui N) : ℂ := sgO b p.1

lemma sgU_sq (b : Dir) (p : Ui N) : sgU b p * sgU b p = 1 := by
  unfold sgU sgO; split_ifs <;> norm_num

lemma exp_off (b : Dir) (o : Option Dir) : Complex.exp (-(2 * Real.pi * I * (offU o b : ℂ))) = sgO b o := by
  unfold sgO
  rcases o with _ | i
  · simp [offU]
  · by_cases h : i = b
    · subst h
      have : (-(2 * Real.pi * I * (((offU (some i) i : ℝ)) : ℂ))) = -(Real.pi * I) := by
        simp [offU]; ring
      rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    · have : offU (some i) b = 0 := by simp [offU, Ne.symm h]
      rw [this]; simp [h]

lemma sgO_inv (b : Dir) (o : Option Dir) : (sgO b o)⁻¹ = sgO b o := by
  unfold sgO; split_ifs <;> norm_num

lemma exp_uU (b : Dir) (o o' : Option Dir) (z : Pt ℤ) :
    Complex.exp (-(2 * Real.pi * I * (uU o o' z b : ℂ))) = sgO b o * sgO b o' := by
  have e : (-(2 * Real.pi * I * (uU o o' z b : ℂ))) = ((-(z b) : ℤ) : ℂ) * (2 * Real.pi * I) +
      (-(2 * Real.pi * I * (offU o b : ℂ)) + -(-(2 * Real.pi * I * (offU o' b : ℂ)))) := by
    show (-(2 * Real.pi * I * (((ptR z b + offU o b - offU o' b : ℝ)) : ℂ))) = _
    simp only [ptR]
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_add, exp_off, Complex.exp_neg, exp_off,
    sgO_inv]

lemma qper_symU (f : Us → Us → LieEnd N) (b : Dir) : QPer (Pi.single b (2 * Real.pi)) (sgU b) (symU f) := by
  intro k
  refine Matrix.ext fun p p' => ?_
  rw [Sd, Matrix.mul_diagonal, Matrix.diagonal_mul, symU_apply, symU_apply, symb_eq_gS,
    gS_add _ _ k _ (sgU b p * sgU b p')]
  · ring
  intro y _
  rw [sgU, sgU, ← exp_uU b p.1 p'.1 y]
  congr 2
  have : Lib.Torus.Ld (uU p.1 p'.1 y) (Pi.single b (2 * Real.pi)) = 2 * Real.pi * uU p.1 p'.1 y b := by
    have h1 : (Pi.single b (2 * Real.pi) : Dir → ℝ) = (2 * Real.pi) • Pi.single b 1 := by
      rw [← Pi.single_smul]; simp
    rw [h1, map_smul, Lib.Torus.Ld_single, smul_eq_mul]
  rw [this]; push_cast; ring

lemma AmU_Sd (X : Lie N) (b : Dir) : AmU X * Sd (sgU b) = Sd (sgU b) * AmU X := by
  refine Matrix.ext fun p p' => ?_
  rw [Sd, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : p.1 = p'.1
  · simp only [sgU, h]; ring
  · simp [AmU, h]

lemma qper_gF (X : Lie N) (f : ℕ → Us → Us → LieEnd N) (b : Dir) (n : ℕ) :
    QPer (Pi.single b (2 * Real.pi)) (sgU b) (gF (AmU X) (symF f) n) := by
  have q := fun n => qper_symU (f n) b
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | hn
  · exact (q 0).g0 (sgU_sq b)
  · exact (q 0).g1 (sgU_sq b) (q 1) (AmU_Sd X b)
  · exact (q 0).g2 (sgU_sq b) (q 1) (q 2) (AmU_Sd X b)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    intro k; simp [gF]

lemma face_of_qper {σ : (Dir → ℝ) → Matrix (Ui N) (Ui N) ℂ} {b : Dir}
    (h : QPer (Pi.single b (2 * Real.pi)) (sgU b) σ) (p p' : Ui N) {d : Dir → ℝ} (hd : d ∈ cosU p.1 p'.1) :
    Face (fun k => σ k p p') b d := by
  obtain ⟨z, rfl⟩ := hd
  refine face_of_shift fun k => ?_
  rw [h.entry k p p', exp_uU]
  rfl

/-! ## The classes of the entries -/

lemma IsSy.symBd {a : ℤ} {f : (Dir → ℝ) → ℂ} (h : IsSy (a : ℝ) f) : SymBd a f := by
  refine ⟨h.1.continuousOn, ?_⟩
  obtain ⟨C, hC⟩ := h.2 0
  refine ⟨C, fun k hk hk1 => ?_⟩
  have := hC k ⟨hk, lt_of_le_of_lt hk1 (by norm_num)⟩ hk1
  rwa [norm_iteratedFDerivWithin_zero, Nat.cast_zero, sub_zero] at this

lemma SymBd.congr' {a : ℤ} {f g : (Dir → ℝ) → ℂ} (h : SymBd a f) (e : EqOn f g Om) : SymBd a g := by
  refine ⟨h.1.congr fun k hk => (e hk).symm, ?_⟩
  obtain ⟨C, hC⟩ := h.2
  refine ⟨C, fun k hk hk1 => ?_⟩
  rw [← e ⟨hk, lt_of_le_of_lt hk1 (by norm_num)⟩]
  exact hC k hk hk1

lemma pd_shift {σ : (Dir → ℝ) → ℂ} {v : Dir → ℝ} {ζ : ℂ} (h : ∀ k, σ (k + v) = ζ * σ k) (b : Dir) (k : Dir → ℝ) :
    pd b σ (k + v) = ζ * pd b σ k := by
  have h1 := congrArg (fun L => L (Pi.single b 1)) (fderiv_comp_add_right (𝕜 := ℝ) (f := σ) (x := k) v)
  rw [show (fun k => σ (k + v)) = fun k => ζ • σ k from funext h] at h1
  simp only [pd]
  rw [← h1]
  exact congrArg (fun L => L (Pi.single b 1)) (congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := σ) ζ) k)

/-- The entries of a quasi-periodic matrix symbol are `Good`. -/
lemma good_of_qper {a : ℤ} {σ : (Dir → ℝ) → Matrix (Ui N) (Ui N) ℂ} (hs : IsSy (a : ℝ) σ)
    (hq : ∀ b, QPer (Pi.single b (2 * Real.pi)) (sgU b) σ) (p p' : Ui N) :
    Good a (fun k => σ k p p') (cosU p.1 p'.1) := by
  have hb : ∀ b, EqOn (fun k => pdM b σ k p p') (pd b fun k => σ k p p') Om := fun b => pdM_apply_fun hs.1 b p p'
  refine ⟨(hs.entry p p').1, (hs.entry p p').symBd, fun b => ?_, fun b c => ?_, fun b d hd => face_of_qper (hq b) p p' hd,
    fun b c d hd => ?_⟩
  · have h := ((hs.pdM b).entry p p')
    have h' : IsSy ((a - 1 : ℤ) : ℝ) fun k => pdM b σ k p p' := h.cast (by push_cast; ring)
    exact h'.symBd.congr' (hb b)
  · have h := (((hs.pdM b).pdM c).entry p p')
    have h' : IsSy ((a - 2 : ℤ) : ℝ) fun k => pdM c (pdM b σ) k p p' := h.cast (by push_cast; ring)
    exact h'.symBd.congr' fun k hk => pdM2_apply hs.1 b c p p' hk
  · obtain ⟨z, rfl⟩ := hd
    refine face_of_shift fun k => ?_
    refine pd_shift (fun k => ?_) b k
    show σ _ p p' = _
    rw [(hq c).entry k p p', exp_uU]
    rfl

/-! ## Constant matrices acting on the colours and on the types -/

/-- `D ⊗ M`: the diagonal `D` on the types and the matrix `M` on the colours. -/
def tenM (D : Option Dir → ℝ) (M : LieEnd N) : Matrix (Ui N) (Ui N) ℂ := fun p p' =>
  if p.1 = p'.1 then ((D p.1 * M p.2 p'.2 : ℝ) : ℂ) else 0

lemma AmU_eq (X : Lie N) : AmU X = tenM (fun _ => 1) (adMat X) := by
  refine Matrix.ext fun p p' => ?_
  simp [AmU, tenM]

lemma tenM_mul (D : Option Dir → ℝ) (M : LieEnd N) (B : Matrix (Ui N) (Ui N) ℂ) (p p'' : Ui N) :
    (tenM D M * B) p p'' = ∑ γ, ((D p.1 * M p.2 γ : ℝ) : ℂ) * B (p.1, γ) p'' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · simp [tenM]
  · intro o' _ ho'
    simp [tenM, Ne.symm ho']
  · simp

lemma mul_tenM (D : Option Dir → ℝ) (M : LieEnd N) (B : Matrix (Ui N) (Ui N) ℂ) (p p'' : Ui N) :
    (B * tenM D M) p p'' = ∑ γ, B p (p''.1, γ) * ((D p''.1 * M γ p''.2 : ℝ) : ℂ) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p''.1]
  · simp [tenM]
  · intro o' _ ho'
    simp [tenM, ho']
  · simp

lemma tenM_comm (D : Option Dir → ℝ) {M M' : LieEnd N} (h : Commute M M') :
    Commute (tenM D M) (tenM (fun _ => 1) M') := by
  refine Matrix.ext fun p p'' => ?_
  rw [tenM_mul, mul_tenM]
  by_cases hp : p.1 = p''.1
  · have := congrFun (congrFun h.eq p.2) p''.2
    rw [Matrix.mul_apply, Matrix.mul_apply] at this
    simp only [tenM, hp, ↓reduceIte, one_mul, ← ofReal_mul, ← ofReal_sum]
    congr 1
    calc ∑ x, D p''.1 * M p.2 x * M' x p''.2 = D p''.1 * ∑ x, M p.2 x * M' x p''.2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = D p''.1 * ∑ x, M' p.2 x * M x p''.2 := by rw [this]
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  · simp [tenM, hp]

/-- Commutation of the symbol from the commutation of the coefficients. -/
lemma commute_symU {f : Us → Us → LieEnd N} (hm : MomK padL padL f) (D : Option Dir → ℝ) {M : LieEnd N}
    (h : ∀ u u', D u.2 • (M * f u u') = D u'.2 • (f u u' * M)) (k : Dir → ℝ) :
    Commute (tenM D M) (symU f k) := by
  refine Matrix.ext fun p p'' => ?_
  rw [tenM_mul, mul_tenM]
  simp only [symU_apply, symb]
  have hs : ∀ γ δ, Summable fun z => cKer padL padL f p.1 p''.1 γ δ z *
      Complex.exp (-(I * (M3.Extension.kdot k (uU p.1 p''.1 z) : ℂ))) := fun γ δ => summable_symb (hm _ _ γ δ) k
  simp only [← tsum_mul_left, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum (fun γ _ => (hs γ p''.2).mul_left _),
    ← Summable.tsum_finsetSum (fun γ _ => (hs p.2 γ).mul_right _)]
  refine tsum_congr fun z => ?_
  have h1 := congrFun (congrFun (h (padL.site 0 p.1) (padL.site (-z) p''.1)) p.2) p''.2
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, smul_eq_mul, smul_eq_mul,
    Finset.mul_sum, Finset.mul_sum] at h1
  have h2 := congrArg (fun r : ℝ => (r : ℂ) * Complex.exp (-(I * (M3.Extension.kdot k (uU p.1 p''.1 z) : ℂ)))) h1
  simp only [ofReal_sum, Finset.sum_mul] at h2
  refine Eq.trans (Finset.sum_congr rfl fun γ _ => ?_) (h2.trans (Finset.sum_congr rfl fun γ _ => ?_))
  · simp only [cKer, padL]; push_cast; ring
  · simp only [cKer, padL]; push_cast; ring

/-! ## Evenness and symmetry -/

/-- Reindexing of the Fourier series by a reflection of the displacements. -/
lemma symb_refl {c c' : Pt ℤ → ℂ} {u u' : Pt ℤ → Dir → ℝ} (σ : Pt ℤ ≃ Pt ℤ) (hc : ∀ y, c' (σ y) = c y)
    (hu : ∀ y, u' (σ y) = -u y) (k : Dir → ℝ) : symb c u (-k) = symb c' u' k := by
  unfold symb
  rw [← σ.tsum_eq (fun z => c' z * _)]
  refine tsum_congr fun y => ?_
  rw [hc, hu]
  congr 3
  simp [M3.Extension.kdot]

/-- The transposed symbol. -/
lemma symU_transpose {f : Us → Us → LieEnd N} (ht : TIK padL padL f) (hs : ∀ u u', f u' u = (f u u').transpose)
    (k : Dir → ℝ) : (symU f k).transpose = symU f (-k) := by
  refine Matrix.ext fun p p' => ?_
  rw [Matrix.transpose_apply, symU_apply, symU_apply]
  refine (symb_refl (Equiv.neg (Pt ℤ)) (fun y => ?_) (fun y => ?_) k).symm
  · simp only [cKer, Equiv.neg_apply, neg_neg]
    have h1 := ht ((-y, p'.1) : Us) ((0, p.1) : Us)
    have h2 := hs ((-y, p'.1) : Us) ((0, p.1) : Us)
    simp only [padL, zero_sub, neg_neg] at h1
    show ((f (0, p'.1) (y, p.1) p'.2 p.2 : ℝ) : ℂ) = ((f (0, p.1) (-y, p'.1) p.2 p'.2 : ℝ) : ℂ)
    rw [h2, h1, Matrix.transpose_apply]
  · show ptR (-y) + offU p'.1 - offU p.1 = -(ptR y + offU p.1 - offU p'.1)
    rw [Lib.Misc.ptR_neg]; abel

/-- `e_i` or `0`. -/
def unO : Option Dir → Pt ℤ
  | some i => unit i
  | none => 0

lemma ptR_unO (o : Option Dir) : ptR (unO o) = (2 : ℝ) • offU o := by
  rcases o with _ | i
  · simp [unO, offU, Lib.Misc.ptR_zero]
  · funext a
    simp only [unO, offU, ptR, Pi.smul_apply, smul_eq_mul]
    by_cases h : a = i
    · subst h; simp [unit]
    · simp [unit, h]

lemma inv_site (z : Pt ℤ) (o : Option Dir) : padS.inv (padL.site z o) = padL.site (-z - unO o) o := by
  rcases o with _ | i
  · simp [padS, padL, unO]
  · rfl

/-- Evenness of the symbol from the inversion symmetry. -/
lemma evM_symU {f : Us → Us → LieEnd N} (ht : TIK padL padL f) (hi : ∀ u u', f (padS.inv u) (padS.inv u') = f u u') :
    EvM (symU f) := fun k => by
  refine Matrix.ext fun p p' => ?_
  rw [symU_apply, symU_apply]
  refine symb_refl ((Equiv.neg (Pt ℤ)).trans (Equiv.addRight (unO p'.1 - unO p.1))) (fun y => ?_) (fun y => ?_) k
  · simp only [cKer, Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
    rw [← hi (padL.site 0 p.1) (padL.site (-y) p'.1), inv_site, inv_site,
      ht (padL.site (-0 - unO p.1) p.1) (padL.site (- -y - unO p'.1) p'.1)]
    simp only [padL]
    congr 5
    abel
  · simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
    show ptR (-y + (unO p'.1 - unO p.1)) + offU p.1 - offU p'.1 = -(ptR y + offU p.1 - offU p'.1)
    rw [Lib.Misc.ptR_add, ptR_sub, Lib.Misc.ptR_neg, ptR_unO, ptR_unO, two_smul, two_smul]
    abel

end YMFlow.M3.Proofs.Kernels
