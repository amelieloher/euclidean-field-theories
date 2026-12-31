module

public import YMFlow.M3.Proofs.Kernels.LatPad

/-!
# l.kernels, helper: links and points as one set of sites

`Us = ℤ⁴ × Option Dir`: `(x, some i)` is the link `(x,i)`, `(x, none)` the point `x`. The symbols of kernels on `Us`
are matrices over `Ui N`, and the lattice symbols `SS`, `SSR` of the products are the star product `stp`.
-/

@[expose] public section

noncomputable section

open Set Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ}

/-- Links and points. -/
abbrev Us : Type := Pt ℤ × Option Dir

/-- The offsets. -/
def offU : Option Dir → Dir → ℝ
  | some i => (1 / 2 : ℝ) • Pi.single i 1
  | none => 0

/-- `Us` as lattice sites. -/
def padL : LatSite Us (Option Dir) where
  site z o := (z, o)
  cell := Prod.fst
  ty := Prod.snd
  off := offU
  site_cell _ := rfl
  cell_site _ _ := rfl
  ty_site _ _ := rfl

/-- The site data of links and points together. -/
def padS : SiteData Us where
  pos := padL.pos
  shift z u := (u.1 + z, u.2)
  inv u := match u.2 with
    | some i => (-u.1 - unit i, some i)
    | none => (-u.1, none)
  invSign u := match u.2 with
    | some _ => -1
    | none => 1
  perm π u := (fun i => u.1 (π.symm i), u.2.map π)
  refl k u := (Function.update u.1 k (-u.1 k) - (if u.2 = some k then unit k else 0), u.2)
  reflSign k u := if u.2 = some k then -1 else 1

/-- A link as a site. -/
def eL (e : Link ℤ) : Us := (e.1, some e.2)

/-- A point as a site. -/
def eP (x : Pt ℤ) : Us := (x, none)

lemma eL_inj : Function.Injective eL := fun e e' h => by
  simp only [eL, Prod.mk.injEq, Option.some.injEq] at h
  exact Prod.ext h.1 h.2

lemma eP_inj : Function.Injective eP := fun e e' h => by
  simpa only [eP, Prod.mk.injEq, and_true] using h

lemma pos_eL (e : Link ℤ) : padS.pos (eL e) = midpt e := rfl

lemma pos_eP (x : Pt ℤ) : padS.pos (eP x) = ptR x := by
  show ptR x + 0 = ptR x
  rw [add_zero]

lemma shiftPos_padS : Lib.Torus.ShiftPos padS := fun u s => by
  show ptR (s.1 + u) + offU s.2 = ptR s.1 + offU s.2 + ptR u
  rw [Lib.Misc.ptR_add]; abel

/-- The displacement cosets. -/
abbrev cosU (o o' : Option Dir) : Set (Dir → ℝ) := coset padL padL o o'

/-- The displacements. -/
abbrev uU (o o' : Option Dir) (y : Pt ℤ) : Dir → ℝ := uY padL padL o o' y

lemma cKerR_eq {f : Us → Us → LieEnd N} (hf : TIK padL padL f) (o o' : Option Dir) (γ δ : LieIdx N) :
    cKerR padL padL f o o' γ δ = cKer padL padL f o o' γ δ := by
  funext y
  simp only [cKerR, cKer]
  rw [hf (padL.site y o) (padL.site 0 o')]
  simp [padL]

lemma tikR_of_tik {f : Us → Us → LieEnd N} (hf : TIK padL padL f) : TIKR padL padL f := fun s s' => by
  rw [hf s s', hf (padL.site (padL.cell s - padL.cell s') (padL.ty s)) (padL.site 0 (padL.ty s'))]
  simp [padL]

lemma momKR_of_momK {f : Us → Us → LieEnd N} (hf : TIK padL padL f) (hm : MomK padL padL f) :
    MomKR padL padL f := fun o o' γ δ => by
  rw [cKerR_eq hf]; exact hm o o' γ δ

section Mat

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The symbol of a kernel on `Us`. -/
def symU (f : Us → Us → LieEnd N) (k : Dir → ℝ) : Matrix (Ui N) (Ui N) ℂ :=
  Matrix.of fun p p' => symb (cKer padL padL f p.1 p'.1 p.2 p'.2) (uU p.1 p'.1) k

lemma symU_apply (f : Us → Us → LieEnd N) (k : Dir → ℝ) (p p' : Ui N) :
    symU f k p p' = symb (cKer padL padL f p.1 p'.1 p.2 p'.2) (uU p.1 p'.1) k := rfl

lemma contDiff_of_entries {ι : Type*} [Fintype ι] [DecidableEq ι] {n : WithTop ℕ∞} {F : (Dir → ℝ) → Matrix ι ι ℂ}
    (h : ∀ i j, ContDiff ℝ n fun k => F k i j) : ContDiff ℝ n F := by
  have e : F = fun k => ∑ i, ∑ j, sglL i j (F k i j) := by
    funext k
    simp only [sglL_apply]
    exact Matrix.matrix_eq_sum_single (F k)
  rw [e]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => (sglL i j).contDiff.comp (h i j)

lemma contDiff_symU {f : Us → Us → LieEnd N} (hm : MomK padL padL f) : ContDiff ℝ ∞ (symU f) :=
  contDiff_of_entries fun p p' => contDiff_symb (hm p.1 p'.1 p.2 p'.2)

lemma sm_symU {f : Us → Us → LieEnd N} (hm : MomK padL padL f) : Sm (symU f) := (contDiff_symU hm).contDiffOn

lemma pdM_apply_fun {ι : Type*} [Fintype ι] [DecidableEq ι] {F : (Dir → ℝ) → Matrix ι ι ℂ} (hF : Sm F) (b : Dir)
    (i j : ι) : EqOn (fun k => pdM b F k i j) (pd b fun k => F k i j) Om := fun _ hk => pdM_apply (hF.dAt hk) b i j

lemma pdM2_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {F : (Dir → ℝ) → Matrix ι ι ℂ} (hF : Sm F) (b c : Dir)
    (i j : ι) {k : Dir → ℝ} (hk : k ∈ Om) : pdM c (pdM b F) k i j = pd c (pd b fun k => F k i j) k := by
  rw [pdM_apply ((hF.pdM b).dAt hk)]
  have h := Filter.eventuallyEq_of_mem (isOpen_Om.mem_nhds hk) (pdM_apply_fun hF b i j)
  simp only [pd]
  rw [h.fderiv_eq]

/-- The entry of `M₁`. -/
lemma M1_one_apply {F Y : (Dir → ℝ) → Matrix (Ui N) (Ui N) ℂ} (X : Lie N) (hF : Sm F) (hY : Sm Y) {k : Dir → ℝ}
    (hk : k ∈ Om) (p p'' : Ui N) : M1 (AmU X) F Y k p p'' =
      ∑ γ, (((adMat X ^ 1) p.2 γ : ℝ) : ℂ) * ∑ p', (-(1 / 2 : ℂ)) *
        (pd 0 (fun k => F k (p.1, γ) p') k * pd 1 (fun k => Y k p' p'') k -
          pd 1 (fun k => F k (p.1, γ) p') k * pd 0 (fun k => Y k p' p'') k) := by
  rw [M1, smul_mul_assoc, Matrix.smul_apply, ← pow_one (AmU X), AmU_pow_mul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib, mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [pdM_apply (hF.dAt hk), pdM_apply (hF.dAt hk), pdM_apply (hY.dAt hk), pdM_apply (hY.dAt hk)]

/-- The entry of `M₂`. -/
lemma M2_two_apply {F Y : (Dir → ℝ) → Matrix (Ui N) (Ui N) ℂ} (X : Lie N) (hF : Sm F) (hY : Sm Y) {k : Dir → ℝ}
    (hk : k ∈ Om) (p p'' : Ui N) : M2 (AmU X) F Y k p p'' =
      ∑ γ, (((adMat X ^ 2) p.2 γ : ℝ) : ℂ) * ∑ p', (1 / 8 : ℂ) *
        (pd 0 (pd 0 fun k => F k (p.1, γ) p') k * pd 1 (pd 1 fun k => Y k p' p'') k +
          pd 1 (pd 1 fun k => F k (p.1, γ) p') k * pd 0 (pd 0 fun k => Y k p' p'') k -
          2 * (pd 0 (pd 1 fun k => F k (p.1, γ) p') k * pd 0 (pd 1 fun k => Y k p' p'') k)) := by
  rw [M2, smul_mul_assoc, Matrix.smul_apply, ← pow_two, AmU_pow_mul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
    Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [pdM2_apply hF _ _ _ _ hk, pdM2_apply hF _ _ _ _ hk, pdM2_apply hF _ _ _ _ hk, pdM2_apply hY _ _ _ _ hk,
    pdM2_apply hY _ _ _ _ hk, pdM2_apply hY _ _ _ _ hk, Complex.real_smul]
  norm_num

lemma B1_eq {c : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hc : Mom c u) (σ : (Dir → ℝ) → ℂ) (k : Dir → ℝ) :
    B1 c u σ k = (-(1 / 2 : ℂ)) * (pd 0 (symb c u) k * pd 1 σ k - pd 1 (symb c u) k * pd 0 σ k) := by
  have h : ∀ a, symb (cU c u a) u k = I * pd a (symb c u) k := fun a => symb_mul_coord hc a k
  rw [B1, h, h]
  linear_combination ((1 / 2 : ℂ) * (pd 0 (symb c u) k * pd 1 σ k - pd 1 (symb c u) k * pd 0 σ k)) * I_mul_I

lemma B2_eq {c : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hc : Mom c u) (σ : (Dir → ℝ) → ℂ) (k : Dir → ℝ) :
    B2 c u σ k = (1 / 8 : ℂ) * (pd 0 (pd 0 (symb c u)) k * pd 1 (pd 1 σ) k +
      pd 1 (pd 1 (symb c u)) k * pd 0 (pd 0 σ) k - 2 * (pd 0 (pd 1 (symb c u)) k * pd 0 (pd 1 σ) k)) := by
  have h : ∀ a b, symb (cU (cU c u a) u b) u k = -pd b (pd a (symb c u)) k := fun a b => by
    rw [pd_pd_symb hc a b k, neg_neg]
  rw [B2, h, h, h, I_mul_I]
  ring

/-! ## The lattice symbols of the products are star products -/

/-- The symbols of a family of kernels. -/
def symF (f : ℕ → Us → Us → LieEnd N) : ℕ → (Dir → ℝ) → Matrix (Ui N) (Ui N) ℂ := fun n => symU (f n)

lemma sm_symF {f : ℕ → Us → Us → LieEnd N} (hm : ∀ n, MomK padL padL (f n)) (n : ℕ) : Sm (symF f n) := sm_symU (hm n)

/-- The scalar symbols of a matrix symbol. -/
def entF (Y : ℕ → (Dir → ℝ) → Matrix (Ui N) (Ui N) ℂ) (b : ℕ) (o o' : Option Dir) (δ β : LieIdx N) (k : Dir → ℝ) :
    ℂ := Y b k (o, δ) (o', β)

lemma sum_pad' (G : Ui N → ℂ) : ∑ p', G p' = ∑ δ, ∑ o', G (o', δ) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]

lemma SS_eq_stp (X : Lie N) {f : ℕ → Us → Us → LieEnd N} (hm : ∀ n, MomK padL padL (f n))
    {Y : ℕ → (Dir → ℝ) → Matrix (Ui N) (Ui N) ℂ} (hY : ∀ n, Sm (Y n)) {m : ℕ} (hm2 : m ≤ 2) (o o'' : Option Dir)
    (α β : LieIdx N) {k : Dir → ℝ} (hk : k ∈ Om) :
    SS X padL padL f (entF Y) m o o'' α β k = stp (AmU X) (symF f) Y m k (o, α) (o'', β) := by
  have h0 : ∀ a b, (symF f a k * Y b k) (o, α) (o'', β) = ∑ γ, (((adMat X ^ 0) α γ : ℝ) : ℂ) * ∑ δ, ∑ τ',
      Bsym 0 (cKer padL padL (f a) o τ' γ δ) (uU o τ') (entF Y b τ' o'' δ β) k := fun a b => by
    have := AmU_pow_mul X 0 (symF f a k * Y b k) (o, α) (o'', β)
    rw [pow_zero, one_mul] at this
    rw [this]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Matrix.mul_apply, sum_pad']
    rfl
  have h1 : ∀ a b, M1 (AmU X) (symF f a) (Y b) k (o, α) (o'', β) = ∑ γ, (((adMat X ^ 1) α γ : ℝ) : ℂ) *
      ∑ δ, ∑ τ', Bsym 1 (cKer padL padL (f a) o τ' γ δ) (uU o τ') (entF Y b τ' o'' δ β) k := fun a b => by
    rw [M1_one_apply X (sm_symF hm a) (hY b) hk]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [sum_pad']
    congr 1
    refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun τ' _ => ?_
    exact (B1_eq (hm a o τ' γ δ) _ k).symm
  have h2 : ∀ a b, M2 (AmU X) (symF f a) (Y b) k (o, α) (o'', β) = ∑ γ, (((adMat X ^ 2) α γ : ℝ) : ℂ) *
      ∑ δ, ∑ τ', Bsym 2 (cKer padL padL (f a) o τ' γ δ) (uU o τ') (entF Y b τ' o'' δ β) k := fun a b => by
    rw [M2_two_apply X (sm_symF hm a) (hY b) hk]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [sum_pad']
    congr 1
    refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun τ' _ => ?_
    exact (B2_eq (hm a o τ' γ δ) _ k).symm
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
  · simp only [SS, stp, Finset.sum_range_one, zero_add, h0, Nat.sub_zero, Finset.mul_sum]
  · simp only [SS, stp, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, Nat.sub_zero, Finset.mul_sum,
      Matrix.add_apply, Nat.reduceAdd, Nat.sub_self]
  · simp only [SS, stp, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, Nat.sub_zero,
      Finset.mul_sum, Matrix.add_apply, Nat.reduceAdd, Nat.sub_self, Nat.reduceSub]
    ring

lemma SSR_eq_stp (X : Lie N) {g : ℕ → Us → Us → LieEnd N} (ht : ∀ n, TIK padL padL (g n))
    (hm : ∀ n, MomK padL padL (g n)) {Y : ℕ → (Dir → ℝ) → Matrix (Ui N) (Ui N) ℂ} (hY : ∀ n, Sm (Y n)) {m : ℕ}
    (hm2 : m ≤ 2) (o o'' : Option Dir) (α β : LieIdx N) {k : Dir → ℝ} (hk : k ∈ Om) :
    SSR X padL padL g (entF Y) m o o'' α β k = stp (AmU X) Y (symF g) m k (o, α) (o'', β) := by
  have h0 : ∀ a b, (Y a k * symF g b k) (o, α) (o'', β) = ∑ γ, (((adMat X ^ 0) α γ : ℝ) : ℂ) * ∑ δ, ∑ τ',
      ((-1) ^ 0 * Bsym 0 (cKerR padL padL (g b) τ' o'' δ β) (uU τ' o'') (entF Y a o τ' γ δ) k) := fun a b => by
    have := AmU_pow_mul X 0 (Y a k * symF g b k) (o, α) (o'', β)
    rw [pow_zero, one_mul] at this
    rw [this]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Matrix.mul_apply, sum_pad']
    congr 1
    refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun τ' _ => ?_
    rw [cKerR_eq (ht b), pow_zero, one_mul]
    exact mul_comm _ _
  have h1 : ∀ a b, M1 (AmU X) (Y a) (symF g b) k (o, α) (o'', β) = ∑ γ, (((adMat X ^ 1) α γ : ℝ) : ℂ) *
      ∑ δ, ∑ τ', ((-1) ^ 1 * Bsym 1 (cKerR padL padL (g b) τ' o'' δ β) (uU τ' o'') (entF Y a o τ' γ δ) k) :=
    fun a b => by
    rw [M1_one_apply X (hY a) (sm_symF hm b) hk]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [sum_pad']
    congr 1
    refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun τ' _ => ?_
    rw [cKerR_eq (ht b)]
    have := B1_eq (hm b τ' o'' δ β) (entF Y a o τ' γ δ) k
    show _ = (-1) ^ 1 * B1 _ _ _ k
    rw [this]
    show (-(1 / 2 : ℂ)) * (pd 0 (entF Y a o τ' γ δ) k * pd 1 (symb _ _) k - pd 1 (entF Y a o τ' γ δ) k *
      pd 0 (symb _ _) k) = _
    ring
  have h2 : ∀ a b, M2 (AmU X) (Y a) (symF g b) k (o, α) (o'', β) = ∑ γ, (((adMat X ^ 2) α γ : ℝ) : ℂ) *
      ∑ δ, ∑ τ', ((-1) ^ 2 * Bsym 2 (cKerR padL padL (g b) τ' o'' δ β) (uU τ' o'') (entF Y a o τ' γ δ) k) :=
    fun a b => by
    rw [M2_two_apply X (hY a) (sm_symF hm b) hk]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [sum_pad']
    congr 1
    refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun τ' _ => ?_
    rw [cKerR_eq (ht b)]
    have := B2_eq (hm b τ' o'' δ β) (entF Y a o τ' γ δ) k
    show _ = (-1) ^ 2 * B2 _ _ _ k
    rw [this]
    show (1 / 8 : ℂ) * (pd 0 (pd 0 (entF Y a o τ' γ δ)) k * pd 1 (pd 1 (symb _ _)) k +
      pd 1 (pd 1 (entF Y a o τ' γ δ)) k * pd 0 (pd 0 (symb _ _)) k -
      2 * (pd 0 (pd 1 (entF Y a o τ' γ δ)) k * pd 0 (pd 1 (symb _ _)) k)) = _
    ring
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
  · simp only [SSR, stp, Finset.sum_range_one, zero_add, h0, Nat.sub_zero, Finset.mul_sum]
  · simp only [SSR, stp, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, Nat.sub_zero, Finset.mul_sum,
      Matrix.add_apply, Nat.reduceAdd, Nat.sub_self]
  · simp only [SSR, stp, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, Nat.sub_zero,
      Finset.mul_sum, Matrix.add_apply, Nat.reduceAdd, Nat.sub_self, Nat.reduceSub]
    ring

end Mat

end YMFlow.M3.Proofs.Kernels
