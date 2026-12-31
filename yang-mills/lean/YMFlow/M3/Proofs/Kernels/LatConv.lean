module

public import YMFlow.M3.Proofs.Kernels.LatCore
public import YMFlow.M3.Proofs.Kernels.FarIBP

/-!
# l.kernels, helper: convolutions with the magnetic weights

For a kernel `c` with all moments at the displacements `u_z` and `F ≡ s·ext_n(σ)` on the displacements `L'`:
`Σ_z c_z w(u_z, d - u_z)^ε/ε! F(d - u_z) ≡ s·ext(B_ε)` with `w(u,v) = ½(u₀v₁ - u₁v₀)` and
`B₀ = ĉσ`, `B₁ = (i/2)(ĉ₀∂₁σ - ĉ₁∂₀σ)`, `B₂ = (i²/8)(ĉ₀₀∂₁∂₁σ - 2ĉ₁₀∂₀∂₁σ + ĉ₁₁∂₀∂₀σ)`, `ĉ_{ab…}` the symbols of
`c u_a u_b …` (rules (E2), (E3)).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

variable {χ : ℝ → ℝ} {L L' : Set (Dir → ℝ)}

/-! ## Linearity of `ext` -/

lemma ext_const_mul (χ : ℝ → ℝ) (n : ℕ) (c : ℂ) (σ : (Dir → ℝ) → ℂ) (d : Dir → ℝ) :
    ext χ n (fun k => c * σ k) d = c * ext χ n σ d := by
  unfold ext
  rw [← integral_const_mul]
  congr 1; funext k; ring

lemma ext_add (hχ : IsCutoff χ) {a b : ℤ} {σ τ : (Dir → ℝ) → ℂ} (hσ : SymBd a σ) (hτ : SymBd b τ) {n : ℕ}
    (han : 0 < a + n + 4) (hbn : 0 < b + n + 4) (d : Dir → ℝ) :
    ext χ n (fun k => σ k + τ k) d = ext χ n σ d + ext χ n τ d := by
  unfold ext
  rw [← integral_add (integrableOn_ext hχ hσ han d) (integrableOn_ext hχ hτ hbn d)]
  congr 1; funext k; ring

lemma ext_congr (χ : ℝ → ℝ) (n : ℕ) {σ τ : (Dir → ℝ) → ℂ} (h : ∀ k ∈ Om, σ k = τ k) (d : Dir → ℝ) :
    ext χ n σ d = ext χ n τ d := by
  unfold ext
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Box, ae_restrict_ne_zero Box] with k hk hk0
  rw [h k (mem_Om_of_Box hk hk0)]

lemma SymBd.const_mul {a : ℤ} {σ : (Dir → ℝ) → ℂ} (hσ : SymBd a σ) (c : ℂ) : SymBd a fun k => c * σ k :=
  hσ.mul_continuous_bdd continuous_const (S := ‖c‖) fun _ => le_rfl

lemma SymBd.add {a : ℤ} {σ τ : (Dir → ℝ) → ℂ} (hσ : SymBd a σ) (hτ : SymBd a τ) : SymBd a fun k => σ k + τ k := by
  refine ⟨hσ.1.add hτ.1, ?_⟩
  obtain ⟨C, hC⟩ := hσ.2
  obtain ⟨C', hC'⟩ := hτ.2
  exact ⟨C + C', fun k hk0 hk1 => (norm_add_le _ _).trans (by
    have := hC k hk0 hk1; have := hC' k hk0 hk1; rw [add_mul]; linarith)⟩

lemma SymBd.sub {a : ℤ} {σ τ : (Dir → ℝ) → ℂ} (hσ : SymBd a σ) (hτ : SymBd a τ) : SymBd a fun k => σ k - τ k := by
  have := hσ.add (hτ.const_mul (-1))
  simpa [sub_eq_add_neg] using this

lemma SymBd.symb_mul {a : ℤ} {σ : (Dir → ℝ) → ℂ} (hσ : SymBd a σ) {p : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ}
    (hp : Mom p u) : SymBd a fun k => symb p u k * σ k :=
  hσ.mul_continuous_bdd (continuous_symb hp) (norm_symb_le hp)

/-! ## The rules with a scalar factor -/

/-- (E3) with a factor. -/
lemma eqP_coordS (hχ : IsCutoff χ) {σ : (Dir → ℝ) → ℂ} (hσ : ContDiffOn ℝ ∞ σ Om) {a : ℤ}
    (ha : SymBd a σ) {b : Dir} (hpa : SymBd (a - 1) (pd b σ)) {n : ℕ} (han : 0 < a + n + 4)
    (hface : ∀ d ∈ L, Face σ b d) {F : (Dir → ℝ) → ℂ} {s : ℂ} (hF : EqP L F fun d => s * ext χ n σ d) :
    EqP L (fun d => (d b : ℂ) * F d) (fun d => s * I * ext χ (n + 1) (pd b σ) d) := by
  obtain ⟨g, hg, e⟩ := hF
  obtain ⟨hP, hE⟩ := coord_ext hχ hσ ha hpa han
  have hP' : IsPoly fun d => -I * ∫ k in Box, σ k * (cchi χ b k * tT (n + 1) k d) := ⟨n + 1, hP⟩
  refine ⟨_, (hP'.const_mul s).add ((isPoly_coord b).mul hg), fun d hd => ?_⟩
  simp only
  rw [e d hd, mul_add, ← mul_assoc, mul_comm (d b : ℂ) s, mul_assoc, hE d (hface d hd)]
  ring

/-- (E2) with a factor. -/
lemma eqP_convS (hχ : IsCutoff χ) {a : ℤ} {σ : (Dir → ℝ) → ℂ} (hσ : SymBd a σ) {n : ℕ} (han : 0 < a + n + 4)
    {p : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hp : Mom p u) {F : (Dir → ℝ) → ℂ} {s : ℂ}
    (hF : EqP L' F fun d => s * ext χ n σ d) (hL : ∀ d ∈ L, ∀ z, d - u z ∈ L') :
    (∀ d ∈ L, Summable fun z => p z * F (d - u z)) ∧
      EqP L (fun d => ∑' z, p z * F (d - u z)) (fun d => s * ext χ n (fun k => symb p u k * σ k) d) := by
  obtain ⟨g, hg, e⟩ := hF
  obtain ⟨hs1, hP⟩ := conv_ext hχ hσ han hp
  obtain ⟨hs2, hg2⟩ := hg.mom_sum hp
  have ee : ∀ d ∈ L, ∀ z, p z * F (d - u z) = s * (p z * ext χ n σ (d - u z)) + p z * g (d - u z) :=
    fun d hd z => by rw [e _ (hL d hd z)]; ring
  have hs1' : ∀ d, Summable fun z => s * (p z * ext χ n σ (d - u z)) := fun d => (hs1 d).mul_left s
  refine ⟨fun d hd => ((hs1' d).add (hs2 d)).congr fun z => (ee d hd z).symm, _,
    hg2.sub (IsPoly.const_mul ⟨n, hP⟩ s), fun d hd => ?_⟩
  simp only
  rw [tsum_congr (ee d hd), Summable.tsum_add (hs1' d) (hs2 d), tsum_mul_left]
  ring

/-! ## The weights -/

/-- `w(u,v) = ½(u₀v₁ - u₁v₀)`. -/
def wW (u v : Dir → ℝ) : ℝ := (1 / 2) * (u 0 * v 1 - u 1 * v 0)

/-- The kernel `c u_a`. -/
def cU (c : Pt ℤ → ℂ) (u : Pt ℤ → Dir → ℝ) (a : Dir) : Pt ℤ → ℂ := fun z => c z * (u z a : ℂ)

/-- The symbol of order one. -/
def B1 (c : Pt ℤ → ℂ) (u : Pt ℤ → Dir → ℝ) (σ : (Dir → ℝ) → ℂ) (k : Dir → ℝ) : ℂ :=
  (1 / 2 : ℂ) * I * (symb (cU c u 0) u k * pd 1 σ k - symb (cU c u 1) u k * pd 0 σ k)

/-- The symbol of order two. -/
def B2 (c : Pt ℤ → ℂ) (u : Pt ℤ → Dir → ℝ) (σ : (Dir → ℝ) → ℂ) (k : Dir → ℝ) : ℂ :=
  (1 / 8 : ℂ) * (I * I) * (symb (cU (cU c u 0) u 0) u k * pd 1 (pd 1 σ) k -
    2 * symb (cU (cU c u 1) u 0) u k * pd 0 (pd 1 σ) k + symb (cU (cU c u 1) u 1) u k * pd 0 (pd 0 σ) k)

/-- The hypotheses on the symbol. -/
structure Good (a : ℤ) (σ : (Dir → ℝ) → ℂ) (L : Set (Dir → ℝ)) : Prop where
  smooth : ContDiffOn ℝ ∞ σ Om
  bd0 : SymBd a σ
  bd1 : ∀ b, SymBd (a - 1) (pd b σ)
  bd2 : ∀ b c, SymBd (a - 2) (pd c (pd b σ))
  face0 : ∀ b, ∀ d ∈ L, Face σ b d
  face1 : ∀ b c, ∀ d ∈ L, Face (pd b σ) c d

lemma Good.coord (hχ : IsCutoff χ) {a : ℤ} {σ : (Dir → ℝ) → ℂ} (hG : Good a σ L) {n : ℕ} (han : 0 < a + n + 4)
    {F : (Dir → ℝ) → ℂ} {s : ℂ} (hF : EqP L F fun d => s * ext χ n σ d) (b : Dir) :
    EqP L (fun d => (d b : ℂ) * F d) (fun d => s * I * ext χ (n + 1) (pd b σ) d) :=
  eqP_coordS hχ hG.smooth hG.bd0 (hG.bd1 b) han (hG.face0 b) hF

lemma Good.coord2 (hχ : IsCutoff χ) {a : ℤ} {σ : (Dir → ℝ) → ℂ} (hG : Good a σ L) {n : ℕ} (han : 0 < a + n + 4)
    {F : (Dir → ℝ) → ℂ} {s : ℂ} (hF : EqP L F fun d => s * ext χ n σ d) (b c : Dir) :
    EqP L (fun d => (d c : ℂ) * ((d b : ℂ) * F d)) (fun d => s * I * I * ext χ (n + 2) (pd c (pd b σ)) d) :=
  eqP_coordS hχ (contDiffOn_pd hG.smooth b) (hG.bd1 b)
    (by rw [show a - 1 - 1 = a - 2 by ring]; exact hG.bd2 b c) (by push_cast; omega) (hG.face1 b c)
    (hG.coord hχ han hF b)

lemma ext_lin3 (hχ : IsCutoff χ) {a : ℤ} {A B C : (Dir → ℝ) → ℂ} (hA : SymBd a A) (hB : SymBd a B)
    (hC : SymBd a C) {n : ℕ} (han : 0 < a + n + 4) (x y z : ℂ) (d : Dir → ℝ) :
    ext χ n (fun k => x * A k + y * B k + z * C k) d = x * ext χ n A d + y * ext χ n B d + z * ext χ n C d := by
  rw [ext_add hχ ((hA.const_mul x).add (hB.const_mul y)) (hC.const_mul z) han han,
    ext_add hχ (hA.const_mul x) (hB.const_mul y) han han, ext_const_mul, ext_const_mul, ext_const_mul]

lemma conv_w0 (hχ : IsCutoff χ) {a : ℤ} {σ : (Dir → ℝ) → ℂ} (hσ : SymBd a σ) {n : ℕ} (han : 0 < a + n + 4)
    {c : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hp : Mom c u) {F : (Dir → ℝ) → ℂ} {s : ℂ}
    (hF : EqP L' F fun d => s * ext χ n σ d) (hL : ∀ d ∈ L, ∀ z, d - u z ∈ L') :
    (∀ d ∈ L, Summable fun z => c z * F (d - u z)) ∧
      EqP L (fun d => ∑' z, c z * F (d - u z)) (fun d => s * ext χ n (fun k => symb c u k * σ k) d) :=
  eqP_convS hχ hσ han hp hF hL

lemma Mom.cU {c : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hp : Mom c u) (a : Dir) : Mom (cU c u a) u :=
  hp.mul_coord a

lemma conv_w1 (hχ : IsCutoff χ) {a : ℤ} {σ : (Dir → ℝ) → ℂ} (hG : Good a σ L') {n : ℕ} (han : 0 < a + n + 4)
    {c : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hp : Mom c u) {F : (Dir → ℝ) → ℂ} {s : ℂ}
    (hF : EqP L' F fun d => s * ext χ n σ d) (hL : ∀ d ∈ L, ∀ z, d - u z ∈ L') :
    (∀ d ∈ L, Summable fun z => c z * ((wW (u z) (d - u z) : ℂ) * F (d - u z))) ∧
      EqP L (fun d => ∑' z, c z * ((wW (u z) (d - u z) : ℂ) * F (d - u z)))
        (fun d => s * ext χ (n + 1) (B1 c u σ) d) := by
  have han' : 0 < a - 1 + ((n + 1 : ℕ) : ℤ) + 4 := by push_cast; omega
  obtain ⟨s1, e1⟩ := eqP_convS hχ (hG.bd1 1) han' (hp.cU 0) (hG.coord hχ han hF 1) hL
  obtain ⟨s2, e2⟩ := eqP_convS hχ (hG.bd1 0) han' (hp.cU 1) (hG.coord hχ han hF 0) hL
  have ee : ∀ d z, c z * ((wW (u z) (d - u z) : ℂ) * F (d - u z)) =
      (1 / 2 : ℂ) * (cU c u 0 z * (((d - u z) 1 : ℝ) * F (d - u z))) +
      (-(1 / 2) : ℂ) * (cU c u 1 z * (((d - u z) 0 : ℝ) * F (d - u z))) := fun d z => by
    simp only [wW, cU]; push_cast; ring
  have hs : ∀ d ∈ L, Summable fun z => c z * ((wW (u z) (d - u z) : ℂ) * F (d - u z)) := fun d hd =>
    (((s1 d hd).mul_left (1 / 2 : ℂ)).add ((s2 d hd).mul_left (-(1 / 2) : ℂ))).congr fun z => (ee d z).symm
  refine ⟨hs, ?_⟩
  have h3 := (e1.const_mul (1 / 2 : ℂ)).add (e2.const_mul (-(1 / 2) : ℂ))
  refine (EqP.of_eq fun d hd => ?_).trans (h3.trans (EqP.of_eq fun d _ => ?_))
  · rw [tsum_congr (ee d), Summable.tsum_add ((s1 d hd).mul_left _) ((s2 d hd).mul_left _), tsum_mul_left,
      tsum_mul_left]
  · have hA := (hG.bd1 1).symb_mul (hp.cU 0)
    have hB := (hG.bd1 0).symb_mul (hp.cU 1)
    have e := ext_lin3 hχ hA hB (hB.const_mul 0) han' ((1 / 2 : ℂ) * I) (-((1 / 2 : ℂ) * I)) 0 d
    have e' : ext χ (n + 1) (B1 c u σ) d = ext χ (n + 1) (fun k => (1 / 2 : ℂ) * I *
        (symb (cU c u 0) u k * pd 1 σ k) + -((1 / 2 : ℂ) * I) * (symb (cU c u 1) u k * pd 0 σ k) +
        0 * (0 * (symb (cU c u 1) u k * pd 0 σ k))) d := by
      congr 1; funext k; simp only [B1]; ring
    rw [e', e]
    ring

lemma conv_w2 (hχ : IsCutoff χ) {a : ℤ} {σ : (Dir → ℝ) → ℂ} (hG : Good a σ L') {n : ℕ} (han : 0 < a + n + 4)
    {c : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hp : Mom c u) {F : (Dir → ℝ) → ℂ} {s : ℂ}
    (hF : EqP L' F fun d => s * ext χ n σ d) (hL : ∀ d ∈ L, ∀ z, d - u z ∈ L') :
    (∀ d ∈ L, Summable fun z => c z * ((wW (u z) (d - u z) ^ 2 / 2 : ℝ) * F (d - u z))) ∧
      EqP L (fun d => ∑' z, c z * ((wW (u z) (d - u z) ^ 2 / 2 : ℝ) * F (d - u z)))
        (fun d => s * ext χ (n + 2) (B2 c u σ) d) := by
  have han' : 0 < a - 2 + ((n + 2 : ℕ) : ℤ) + 4 := by push_cast; omega
  obtain ⟨s1, e1⟩ := eqP_convS hχ (hG.bd2 1 1) han' ((hp.cU 0).cU 0) (hG.coord2 hχ han hF 1 1) hL
  obtain ⟨s2, e2⟩ := eqP_convS hχ (hG.bd2 1 0) han' ((hp.cU 1).cU 0) (hG.coord2 hχ han hF 1 0) hL
  obtain ⟨s3, e3⟩ := eqP_convS hχ (hG.bd2 0 0) han' ((hp.cU 1).cU 1) (hG.coord2 hχ han hF 0 0) hL
  have ee : ∀ d z, c z * ((wW (u z) (d - u z) ^ 2 / 2 : ℝ) * F (d - u z)) =
      (1 / 8 : ℂ) * (cU (cU c u 0) u 0 z * (((d - u z) 1 : ℝ) * (((d - u z) 1 : ℝ) * F (d - u z)))) +
      (-(2 / 8) : ℂ) * (cU (cU c u 1) u 0 z * (((d - u z) 0 : ℝ) * (((d - u z) 1 : ℝ) * F (d - u z)))) +
      (1 / 8 : ℂ) * (cU (cU c u 1) u 1 z * (((d - u z) 0 : ℝ) * (((d - u z) 0 : ℝ) * F (d - u z)))) :=
    fun d z => by simp only [wW, cU]; push_cast; ring
  have hs : ∀ d ∈ L, Summable fun z => c z * ((wW (u z) (d - u z) ^ 2 / 2 : ℝ) * F (d - u z)) := fun d hd =>
    ((((s1 d hd).mul_left _).add ((s2 d hd).mul_left _)).add ((s3 d hd).mul_left _)).congr
      fun z => (ee d z).symm
  refine ⟨hs, ?_⟩
  have h3 := ((e1.const_mul (1 / 8 : ℂ)).add (e2.const_mul (-(2 / 8) : ℂ))).add (e3.const_mul (1 / 8 : ℂ))
  refine (EqP.of_eq fun d hd => ?_).trans (h3.trans (EqP.of_eq fun d _ => ?_))
  · rw [tsum_congr (ee d), Summable.tsum_add (((s1 d hd).mul_left _).add ((s2 d hd).mul_left _))
      ((s3 d hd).mul_left _), Summable.tsum_add ((s1 d hd).mul_left _) ((s2 d hd).mul_left _), tsum_mul_left,
      tsum_mul_left, tsum_mul_left]
  · have hA := (hG.bd2 1 1).symb_mul ((hp.cU 0).cU 0)
    have hB := (hG.bd2 1 0).symb_mul ((hp.cU 1).cU 0)
    have hC := (hG.bd2 0 0).symb_mul ((hp.cU 1).cU 1)
    have e := ext_lin3 hχ hA hB hC han' ((1 / 8 : ℂ) * (I * I)) (-(2 / 8 : ℂ) * (I * I)) ((1 / 8 : ℂ) * (I * I)) d
    have e' : ext χ (n + 2) (B2 c u σ) d = ext χ (n + 2) (fun k => (1 / 8 : ℂ) * (I * I) *
        (symb (cU (cU c u 0) u 0) u k * pd 1 (pd 1 σ) k) + -(2 / 8 : ℂ) * (I * I) *
        (symb (cU (cU c u 1) u 0) u k * pd 0 (pd 1 σ) k) + (1 / 8 : ℂ) * (I * I) *
        (symb (cU (cU c u 1) u 1) u k * pd 0 (pd 0 σ) k)) d := by
      congr 1; funext k; simp only [B2]; ring
    rw [e', e]
    ring

end YMFlow.M3.Proofs.Kernels
