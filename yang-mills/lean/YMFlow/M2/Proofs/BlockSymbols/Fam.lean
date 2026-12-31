module

public import YMFlow.M2.Proofs.BlockSymbols.Low3
public import YMFlow.M2.Proofs.BlockSymbols.Red

/-!
# x.blocksymbols: the operators without square roots (11:356-389)

`SI = (𝒦̃ ⊕ 1) + N(∇̃ ⊕ 0)N_ℬ⁻¹(∇̃ ⊕ 0)*N` and `SII = (∇̃ ⊕ 0)*N(∇̃ ⊕ 0)`, where `N = (1-ϑ) + ϑ(𝒜𝒜*)⁻¹`, `N_ℬ = (1-ϑ) + ϑ(ℬℬ*)⁻¹`:
`𝒜_ϑ⁻¹(□+η²)𝒜_ϑ⁻¹ = SI + η²N` and `ℬ_ϑ⁻¹(□'+η²)ℬ_ϑ⁻¹ = SII + η²N_ℬ`. They are uniformly bounded families (`bc_SI`, `bc_SII`), and
their symbols at `t = 0` are those of `boxI`, `boxII`, the same for all `X` (`rs_SI`, `rs_SII`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BlockSymbols

open YMFlow YMFlow.M2 YMFlow.Lib.Torus Matrix
open scoped Matrix ComplexOrder

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

section Defs

variable (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)

/-- `∇̃ ⊕ 0`. -/
def DD : TKernel (CellIdx K.b N ⊕ CellIdx 1 N) (FunIdx K.b N) :=
  TKernel.fromRows (gradTilde K.b X) (0 : TKernel (CellIdx 1 N) (FunIdx K.b N))

def EI (θ : ℝ) : TKernel (CellIdx K.b N ⊕ CellIdx 1 N) (CellIdx K.b N ⊕ CellIdx 1 N) :=
  (DD K X).mul ((Nk θ (BBstar K.b X).inv).inv.mul (DD K X).adj)

def SI (θ : ℝ) : TKernel (CellIdx K.b N ⊕ CellIdx 1 N) (CellIdx K.b N ⊕ CellIdx 1 N) :=
  tkSum (Ktilde K.b W0 X) TKernel.one +
    ((Nk θ (AAstar K W0 X).inv).mul (EI K X θ)).mul (Nk θ (AAstar K W0 X).inv)

def SII (θ : ℝ) : TKernel (FunIdx K.b N) (FunIdx K.b N) :=
  (DD K X).adj.mul ((Nk θ (AAstar K W0 X).inv).mul (DD K X))

variable (X' : Lie N) (θ : ℝ)

theorem Nk0 {ι : Type} [Fintype ι] [DecidableEq ι] {O P : TKernel ι ι} (h : O 0 = P 0) : Nk θ O 0 = Nk θ P 0 :=
  add0 rfl (smul0 θ h)

theorem DD0 : DD K X 0 = DD K X' 0 := fromRows0 (gradTilde0 K.b X X') rfl

theorem SI0 : SI K W0 X θ 0 = SI K W0 X' θ 0 := by
  have hN := Nk0 θ (inv0 (AAstar0 K W0 X X'))
  exact add0 (tkSum0 (Ktilde0 K.b W0 X X') rfl) (mul0 (mul0 hN (mul0 (DD0 K X X')
    (mul0 (inv0 (Nk0 θ (inv0 (BBstar0 X X' K.b)))) (adj0 (DD0 K X X'))))) hN)

theorem SII0 : SII K W0 X θ 0 = SII K W0 X' θ 0 :=
  mul0 (adj0 (DD0 K X X')) (mul0 (Nk0 θ (inv0 (AAstar0 K W0 X X'))) (DD0 K X X'))

end Defs

section Gen

variable {ι ι' ι'' κ κ' Λ : Type} [Fintype ι] [Fintype ι'] [Fintype ι''] [Fintype κ] [Fintype κ']

theorem rs_mul' (hC : Covariant.Stmt) {a : Matrix ι ι ℝ} {a' : Matrix ι' ι' ℝ} {a'' : Matrix ι'' ι'' ℝ}
    (h1 : a.transpose = -a) (h2 : a'.transpose = -a') (h3 : a''.transpose = -a'') {O : TKernel ι ι'}
    {P : TKernel ι' ι''} (hO : IsCov a a' O) (hP : IsCov a' a'' P) (k : Dir → ℝ) :
    rs (O.mul P) k = rs O k * rs P k := by
  obtain ⟨Oz, hO⟩ := hO
  obtain ⟨Pz, hP⟩ := hP
  exact (rs_mul hC h1 h2 h3 hO hP).2 k

theorem rs_adj' (hC : Covariant.Stmt) {a : Matrix ι ι ℝ} {a' : Matrix ι' ι' ℝ} (h1 : a.transpose = -a)
    (h2 : a'.transpose = -a') {O : TKernel ι ι'} (hO : IsCov a a' O) (k : Dir → ℝ) : rs O.adj k = (rs O k)ᴴ := by
  obtain ⟨Oz, hO⟩ := hO
  exact (rs_adj hC h1 h2 hO).2 k

theorem rs_add' (hC : Covariant.Stmt) {a : Matrix ι ι ℝ} {a' : Matrix ι' ι' ℝ} {O P : TKernel ι ι'}
    (hO : IsCov a a' O) (hP : IsCov a a' P) (k : Dir → ℝ) : rs (O + P) k = rs O k + rs P k := by
  obtain ⟨Oz, hO⟩ := hO
  obtain ⟨Pz, hP⟩ := hP
  exact rs_add hC hO hP k

variable [DecidableEq ι]

theorem rs_Nk (hC : Covariant.Stmt) {a : Matrix ι ι ℝ} {Q : TKernel ι ι} (hQ : IsCov a a Q) {F : Matrix κ ι ℂ}
    {k : Dir → ℝ} (h : rs Q k = Fᴴ * F) (θ : ℝ) : rs (Nk θ Q) k = Nh θ F := by
  rw [Nk, rs_add' hC (YMFlow.Lib.Misc.isCov_smul _ (YMFlow.Lib.Misc.isCov_one (adE := a)))
    (YMFlow.Lib.Misc.isCov_smul _ hQ), rs_smul, rs_smul, rs_one, h]
  rfl

theorem NBd.psd {M : Matrix ι ι ℂ} {n : ℝ} (h : NBd M n) :
    (M - ((n⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
  have hH : (M - ((n⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
    show (M - ((n⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))ᴴ = _
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, h.herm.eq, Complex.star_def, Complex.conj_ofReal]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun v => ?_⟩
  have h1 := herm_swap hH v v
  rw [Complex.star_def, eq_comm, Complex.conj_eq_iff_real] at h1
  obtain ⟨r, hr⟩ := h1
  have e : (star v ⬝ᵥ ((M - ((n⁻¹ : ℝ) : ℂ) • 1) *ᵥ v)).re = qf M v - n⁻¹ * nsq v := by
    simp only [qf, nsq, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, one_mulVec,
      Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul]
  rw [hr, Complex.ofReal_re] at e
  rw [hr]
  exact_mod_cast e ▸ sub_nonneg.2 (h.low v)

theorem bc_Nk {A : Λ → Matrix ι ι ℝ} {Q : Λ → TKernel ι ι} (h : BC A A Q) {θ : Λ → ℝ}
    (hθ : ∀ l, θ l ∈ Set.Icc (0 : ℝ) 1) : BC A A fun l => Nk (θ l) (Q l) :=
  (BC.one.smul (B := 1) fun l => by rw [abs_le]; constructor <;> linarith [(hθ l).1, (hθ l).2]).add
    (h.smul (B := 1) fun l => by rw [abs_le]; constructor <;> linarith [(hθ l).1, (hθ l).2])

theorem bc_tkSum [DecidableEq κ] {A : Λ → Matrix ι ι ℝ} {C : Λ → Matrix κ κ ℝ} (hA : AdOk A) (hC : AdOk C)
    {O : Λ → TKernel ι ι} {P : Λ → TKernel κ κ} (h : BC A A O) (h' : BC C C P) :
    BC (fun l => adSum (A l) (C l)) (fun l => adSum (A l) (C l)) fun l => tkSum (O l) (P l) :=
  ((h.fromCols hA hA hC BC.zero).fromRows (BC.zero.fromCols hC hA hC h')).congr fun l => by
    funext n y y'; ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [tkSum, TKernel.fromRows, TKernel.fromCols]

end Gen

/-! ## The families -/

variable {Λ : Type} {K : Construction N ε} {W0 : LocalAction N c Cj} {c₀ α : ℝ} (p : Pr K W0 c₀)
  {Ai : (Dir → ℝ) → Matrix (FreeIdx K.b N ⊕ (IntIdx K.b N ⊕ CellIdx 1 N)) (CellIdx K.b N ⊕ CellIdx 1 N) ℂ}
  {Bi : (Dir → ℝ) → Matrix (IntIdx K.b N ⊕ FunIdx 1 N) (FunIdx K.b N) ℂ}

/-- The symbols at `t = 0`, computed at one unit vector `X₀`. -/
structure Ref (K : Construction N ε) (W0 : LocalAction N c Cj) (X₀ : Lie N) (α : ℝ)
    (Ai : (Dir → ℝ) → Matrix (FreeIdx K.b N ⊕ (IntIdx K.b N ⊕ CellIdx 1 N)) (CellIdx K.b N ⊕ CellIdx 1 N) ℂ)
    (Bi : (Dir → ℝ) → Matrix (IntIdx K.b N ⊕ FunIdx 1 N) (FunIdx K.b N) ℂ) : Prop where
  hX : ‖X₀‖ = 1
  s : Sy K W0 X₀ α Ai Bi
  hQ : ∀ k, rs (AAstar K W0 X₀).inv k = (Ai k)ᴴ * Ai k
  hQB : ∀ k, rs (BBstar K.b X₀).inv k = (Bi k)ᴴ * Bi k

variable {X₀ : Lie N} (r : Ref K W0 X₀ α Ai Bi) {x : Λ → Lie N} (hx : ∀ l, ‖x l‖ = 1) {θ : Λ → ℝ}
  (hθ : ∀ l, θ l ∈ Set.Icc (0 : ℝ) 1)

include r in
theorem rs_QA (X : Lie N) (k : Dir → ℝ) : rs (AAstar K W0 X).inv k = (Ai k)ᴴ * Ai k := by
  rw [rs_congr0 (inv0 (AAstar0 K W0 X X₀)), r.hQ]

include r in
theorem rs_QB (X : Lie N) (k : Dir → ℝ) : rs (BBstar K.b X).inv k = (Bi k)ᴴ * Bi k := by
  rw [rs_congr0 (inv0 (BBstar0 X X₀ K.b)), r.hQB]

include p hx hθ

theorem bc_NA (hc : 0 < c₀) : BC (fun l => adPair (x l) K.b) (fun l => adPair (x l) K.b)
    fun l => Nk (θ l) (AAstar K W0 (x l)).inv := bc_Nk (bc_Q p hx hc).1 hθ

theorem bc_NB : BC (fun l => adFun (x l) K.b) (fun l => adFun (x l) K.b) fun l => Nk (θ l) (BBstar K.b (x l)).inv :=
  bc_Nk (bc_QB p hx).1 hθ

include r in
theorem bc_RB (hC : Covariant.Stmt) : BC (fun l => adFun (x l) K.b) (fun l => adFun (x l) K.b)
      (fun l => (Nk (θ l) (BBstar K.b (x l)).inv).inv) ∧
    ∀ l, (Nk (θ l) (BBstar K.b (x l)).inv).mul (Nk (θ l) (BBstar K.b (x l)).inv).inv = TKernel.one := by
  have h := (bc_NB p hx hθ).inv_low (ok_fun hx K.b) (a := (1 + α)⁻¹) (inv_pos.2 (by linarith [r.s.pos])) fun l k => by
    rw [rs_Nk hC ((bc_QB p hx).1.cov l) (rs_QB r (x l) k)]
    exact (nbdB r.s (hθ l) k).psd
  exact ⟨h.1, fun l => (h.2 l).1⟩

omit hθ in
theorem bc_DD : BC (fun l => adPair (x l) K.b) (fun l => adFun (x l) K.b) fun l => DD K (x l) :=
  (bc_D p hx).fromRows BC.zero

include r in
theorem bc_EI (hC : Covariant.Stmt) : BC (fun l => adPair (x l) K.b) (fun l => adPair (x l) K.b)
    fun l => EI K (x l) (θ l) :=
  (bc_DD p hx).mul (ok_pair hx K.b) ((bc_RB p r hx hθ hC).1.mul (ok_fun hx K.b)
    ((bc_DD p hx).adj (ok_pair hx K.b) (ok_fun hx K.b)))

omit hθ in
theorem bc_G : BC (fun l => adPair (x l) K.b) (fun l => adPair (x l) K.b)
    fun l => tkSum (Ktilde K.b W0 (x l)) (TKernel.one : TKernel (CellIdx 1 N) (CellIdx 1 N)) :=
  bc_tkSum (ok_cell hx K.b) (ok_cell hx 1) (bc_Kt p hx) BC.one

include r in
theorem bc_SI (hC : Covariant.Stmt) (hc : 0 < c₀) : BC (fun l => adPair (x l) K.b) (fun l => adPair (x l) K.b)
    fun l => SI K W0 (x l) (θ l) :=
  (bc_G p hx).add (((bc_NA p hx hθ hc).mul (ok_pair hx K.b) (bc_EI p r hx hθ hC)).mul (ok_pair hx K.b)
    (bc_NA p hx hθ hc))

theorem bc_SII (hc : 0 < c₀) : BC (fun l => adFun (x l) K.b) (fun l => adFun (x l) K.b)
    fun l => SII K W0 (x l) (θ l) :=
  ((bc_DD p hx).adj (ok_pair hx K.b) (ok_fun hx K.b)).mul (ok_fun hx K.b)
    ((bc_NA p hx hθ hc).mul (ok_pair hx K.b) (bc_DD p hx))

omit hθ in
include r in
theorem rs_SI (hC : Covariant.Stmt) (hc : 0 < c₀) (l : Λ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : Dir → ℝ) :
    rs (SI K W0 (x l) t) k = Sh1 K W0 (x l) (Nh t (Ai k)) (rs (Nk t (BBstar K.b (x l)).inv).inv k) k := by
  have h1 := anti_pair (x l) K.b
  have h2 := YMFlow.Lib.Taylor.adFun_transpose (x l) K.b
  have hθ : ∀ _ : Λ, t ∈ Set.Icc (0 : ℝ) 1 := fun _ => ht
  have cD := (bc_DD p hx).cov l
  have cN := (bc_NA p hx hθ hc).cov l
  have cR := (bc_RB p r hx hθ hC).1.cov l
  have cE := (bc_EI p r hx hθ hC).cov l
  have cDa := YMFlow.Lib.Misc.isCov_adj h1 h2 cD
  have eD : rs (DD K (x l)) k = Dh K (x l) k := by rw [DD, rs_fromRows, rs_zero]; rfl
  have eE : rs (EI K (x l) t) k = Dh K (x l) k * (rs (Nk t (BBstar K.b (x l)).inv).inv k * (Dh K (x l) k)ᴴ) := by
    rw [EI, rs_mul' hC h1 h2 h1 cD (YMFlow.Lib.Misc.isCov_mul cR cDa), rs_mul' hC h2 h2 h1 cR cDa,
      rs_adj' hC h1 h2 cD, eD]
  have eN : rs (Nk t (AAstar K W0 (x l)).inv) k = Nh t (Ai k) := rs_Nk hC ((bc_Q p hx hc).1.cov l) (rs_QA r (x l) k) t
  rw [SI, rs_add' hC ((bc_G p hx).cov l) (YMFlow.Lib.Misc.isCov_mul (YMFlow.Lib.Misc.isCov_mul cN cE) cN),
    rs_mul' hC h1 h1 h1 (YMFlow.Lib.Misc.isCov_mul cN cE) cN, rs_mul' hC h1 h1 h1 cN cE, eN, eE, rs_tkSum, rs_one]
  rfl

omit hθ in
include r in
theorem rs_SII (hC : Covariant.Stmt) (hc : 0 < c₀) (l : Λ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : Dir → ℝ) :
    rs (SII K W0 (x l) t) k = (Dh K (x l) k)ᴴ * (Nh t (Ai k) * Dh K (x l) k) := by
  have h1 := anti_pair (x l) K.b
  have h2 := YMFlow.Lib.Taylor.adFun_transpose (x l) K.b
  have hθ : ∀ _ : Λ, t ∈ Set.Icc (0 : ℝ) 1 := fun _ => ht
  have cD := (bc_DD p hx).cov l
  have cN := (bc_NA p hx hθ hc).cov l
  have cDa := YMFlow.Lib.Misc.isCov_adj h1 h2 cD
  have eD : rs (DD K (x l)) k = Dh K (x l) k := by rw [DD, rs_fromRows, rs_zero]; rfl
  have eN : rs (Nk t (AAstar K W0 (x l)).inv) k = Nh t (Ai k) := rs_Nk hC ((bc_Q p hx hc).1.cov l) (rs_QA r (x l) k) t
  rw [SII, rs_mul' hC h2 h1 h2 cDa (YMFlow.Lib.Misc.isCov_mul cN cD), rs_mul' hC h1 h1 h2 cN cD,
    rs_adj' hC h1 h2 cD, eD, eN]

end YMFlow.M2.Proofs.BlockSymbols
