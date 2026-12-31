module

public import YMFlow.Lib.Haar.PB2
public import YMFlow.Lib.Taylor.Taylor28
public import YMFlow.Paper.Defs.S13Cube
import YMFlow.Lib.Haar.XU1

/-!
# x.cubeproblem: the energy inner product (13:119)

For a law `μ` of Subsection s.hs and `𝖷 ∈ 𝔡(μ)` with square integrable witnesses `g = ∂*𝖷`, `G = d𝖷`,
the triple `(𝖷, g, G)` is an element `u` of `L²(μ; ℝ^J)` (library `emb`), and the energy form is the
bounded bilinear form `Bfull μ u u' = E[g g' + ⟨G, G'⟩]` (library `Bfull`). Here: `Bfull` is symmetric and
nonnegative, `⟨𝖷,H𝖷⟩ = Bfull μ u u` (library `energy_eq`), and `hsInner`, `hsNorm` are `Bfull`
(13:119, polarisation).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped RealInnerProductSpace

namespace YMFlow.M456.Proofs.CubeProblem

open YMFlow YMFlow.Lib.Haar

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `𝖷 ∈ 𝔡(μ)` with the square integrable witnesses `g = ∂*𝖷` and `G = d𝖷`. -/
def Wit (μ : Measure (ι → SU N)) (X : (ι → SU N) → (ι → Lie N)) (g : (ι → SU N) → ℝ)
    (G : (ι → SU N) → HS.TwoForm ι N) : Prop :=
  HS.InFd μ X ∧ HS.IsDivergence μ X g ∧ HS.IsExtDeriv X G ∧ MemLp G 2 μ

theorem exists_wit {μ : Measure (ι → SU N)} {X : (ι → SU N) → (ι → Lie N)} (h : HS.InFd μ X) :
    ∃ g G, Wit μ X g G := by
  obtain ⟨g, hg⟩ := h.2.2.1
  obtain ⟨G, hG, hG2⟩ := h.2.2.2
  exact ⟨g, G, h, hg, hG, hG2⟩

theorem Wit.add {μ : Measure (ι → SU N)} [IsFiniteMeasure μ] {X X' : (ι → SU N) → (ι → Lie N)}
    {g g' : (ι → SU N) → ℝ} {G G' : (ι → SU N) → HS.TwoForm ι N} (h : Wit μ X g G)
    (h' : Wit μ X' g' G') : Wit μ (X + X') (g + g') (G + G') :=
  ⟨YMFlow.Lib.Taylor.inFd_add h.1 h'.1, YMFlow.Lib.Taylor.isDiv_add h.2.1 h'.2.1,
    YMFlow.Lib.Taylor.isExt_add h.2.2.1 h'.2.2.1, h.2.2.2.add h'.2.2.2⟩

theorem Wit.smul {μ : Measure (ι → SU N)} {X : (ι → SU N) → (ι → Lie N)}
    {g : (ι → SU N) → ℝ} {G : (ι → SU N) → HS.TwoForm ι N} (r : ℝ) (h : Wit μ X g G) :
    Wit μ (r • X) (r • g) (r • G) :=
  ⟨YMFlow.Lib.Taylor.inFd_smul r h.1, YMFlow.Lib.Taylor.isDiv_smul r h.2.1,
    YMFlow.Lib.Taylor.isExt_smul r h.2.2.1, h.2.2.2.const_smul r⟩

theorem Wit.sub {μ : Measure (ι → SU N)} [IsFiniteMeasure μ] {X X' : (ι → SU N) → (ι → Lie N)}
    {g g' : (ι → SU N) → ℝ} {G G' : (ι → SU N) → HS.TwoForm ι N} (h : Wit μ X g G)
    (h' : Wit μ X' g' G') : Wit μ (X - X') (g - g') (G - G') := by
  have := h.add (h'.smul (-1))
  simpa [sub_eq_add_neg] using this

omit [DecidableEq ι] in
/-- A square integrable triple has a class in `L²(μ; ℝ^J)`. -/
theorem exists_vec {μ : Measure (ι → SU N)} {X : (ι → SU N) → (ι → Lie N)} {g : (ι → SU N) → ℝ}
    {G : (ι → SU N) → HS.TwoForm ι N} (hX : MemLp X 2 μ) (hg : MemLp g 2 μ) (hG : MemLp G 2 μ) :
    ∃ u : Lp (Fx ι N) 2 μ, (u : (ι → SU N) → Fx ι N) =ᵐ[μ] emb X g G :=
  ⟨(Lib.Haar.memLp_emb hX hg hG).toLp _, (Lib.Haar.memLp_emb hX hg hG).coeFn_toLp⟩

theorem Wit.exists_vec {μ : Measure (ι → SU N)} {X : (ι → SU N) → (ι → Lie N)}
    {g : (ι → SU N) → ℝ} {G : (ι → SU N) → HS.TwoForm ι N} (h : Wit μ X g G) :
    ∃ u : Lp (Fx ι N) 2 μ, (u : (ι → SU N) → Fx ι N) =ᵐ[μ] emb X g G :=
  CubeProblem.exists_vec h.1.2.1 h.2.1.2.1 h.2.2.2

omit [DecidableEq ι] in
theorem ae_emb_add {μ : Measure (ι → SU N)} {u v : Lp (Fx ι N) 2 μ}
    {X X' : (ι → SU N) → (ι → Lie N)} {g g' : (ι → SU N) → ℝ} {G G' : (ι → SU N) → HS.TwoForm ι N}
    (hu : (u : (ι → SU N) → Fx ι N) =ᵐ[μ] emb X g G)
    (hv : (v : (ι → SU N) → Fx ι N) =ᵐ[μ] emb X' g' G') :
    ((u + v : Lp (Fx ι N) 2 μ) : (ι → SU N) → Fx ι N) =ᵐ[μ] emb (X + X') (g + g') (G + G') := by
  filter_upwards [Lp.coeFn_add u v, hu, hv] with U h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, emb_add]

omit [DecidableEq ι] in
theorem ae_emb_sub {μ : Measure (ι → SU N)} {u v : Lp (Fx ι N) 2 μ}
    {X X' : (ι → SU N) → (ι → Lie N)} {g g' : (ι → SU N) → ℝ} {G G' : (ι → SU N) → HS.TwoForm ι N}
    (hu : (u : (ι → SU N) → Fx ι N) =ᵐ[μ] emb X g G)
    (hv : (v : (ι → SU N) → Fx ι N) =ᵐ[μ] emb X' g' G') :
    ((u - v : Lp (Fx ι N) 2 μ) : (ι → SU N) → Fx ι N) =ᵐ[μ] emb (X - X') (g - g') (G - G') := by
  filter_upwards [Lp.coeFn_sub u v, hu, hv] with U h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, emb_sub]

omit [DecidableEq ι] in
theorem ae_emb_smul {μ : Measure (ι → SU N)} {u : Lp (Fx ι N) 2 μ} (r : ℝ)
    {X : (ι → SU N) → (ι → Lie N)} {g : (ι → SU N) → ℝ} {G : (ι → SU N) → HS.TwoForm ι N}
    (hu : (u : (ι → SU N) → Fx ι N) =ᵐ[μ] emb X g G) :
    ((r • u : Lp (Fx ι N) 2 μ) : (ι → SU N) → Fx ι N) =ᵐ[μ] emb (r • X) (r • g) (r • G) := by
  filter_upwards [Lp.coeFn_smul r u, hu] with U h1 h2
  rw [h1, Pi.smul_apply, h2, emb_smul]

theorem ae_emb_rec {μ : Measure (ι → SU N)} (u : Lp (Fx ι N) 2 μ) :
    (u : (ι → SU N) → Fx ι N) =ᵐ[μ] emb (recF u) (recg u) (recG u) :=
  Eventually.of_forall fun U => (emb_rec _ U).symm

omit [DecidableEq ι] in
theorem twoInner_comm (G G' : HS.TwoForm ι N) : HS.twoInner G G' = HS.twoInner G' G := by
  simp only [HS.twoInner, mul_comm (G _ _)]

/-- The energy form is symmetric. -/
theorem Bfull_symm (μ : Measure (ι → SU N)) (u v : Lp (Fx ι N) 2 μ) :
    Bfull μ u v = Bfull μ v u := by
  have h1 := ae_emb_rec u
  have h2 := ae_emb_rec v
  have e1 := Bfull_emb h1 h2
  rw [e1, Bfull_emb h2 h1]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only
  rw [mul_comm, twoInner_comm]

omit [DecidableEq ι] in
theorem Bfull_self_eq {μ : Measure (ι → SU N)} {u : Lp (Fx ι N) 2 μ}
    {X : (ι → SU N) → (ι → Lie N)} {g : (ι → SU N) → ℝ} {G : (ι → SU N) → HS.TwoForm ι N}
    (hu : (u : (ι → SU N) → Fx ι N) =ᵐ[μ] emb X g G) :
    Bfull μ u u = ∫ U, (g U ^ 2 + HS.twoNormSq (G U)) ∂μ := by
  rw [Bfull_emb hu hu]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [twoInner_self, sq]

/-- The energy form is nonnegative. -/
theorem Bfull_self_nonneg (μ : Measure (ι → SU N)) (u : Lp (Fx ι N) 2 μ) : 0 ≤ Bfull μ u u := by
  rw [Bfull_self_eq (ae_emb_rec u)]
  exact integral_nonneg fun U => add_nonneg (sq_nonneg _) (YMFlow.Lib.Misc.twoNormSq_nonneg _)

/-- The energy is the energy form at the class of the triple. -/
theorem energy_wit {μ : Measure (ι → SU N)} (hμ : HS.IsLaw μ) {X : (ι → SU N) → (ι → Lie N)}
    {g : (ι → SU N) → ℝ} {G : (ι → SU N) → HS.TwoForm ι N} (h : Wit μ X g G)
    {u : Lp (Fx ι N) 2 μ} (hu : (u : (ι → SU N) → Fx ι N) =ᵐ[μ] emb X g G) :
    HS.energy μ X = ENNReal.ofReal (Bfull μ u u) := by
  haveI := hμ.1
  obtain ⟨d⟩ := IsLaw.data hμ
  rw [energy_eq d h.1 h.2.1 h.2.2.1 h.2.2.2, Bfull_self_eq hu]
  have hint : Integrable (fun U => g U ^ 2 + HS.twoNormSq (G U)) μ :=
    ((memLp_two_iff_integrable_sq h.2.1.2.1.1).1 h.2.1.2.1).add (integrable_twoNormSq h.2.2.2)
  exact (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun U =>
    add_nonneg (sq_nonneg _) (YMFlow.Lib.Misc.twoNormSq_nonneg _))).symm

theorem energy_toReal_wit {μ : Measure (ι → SU N)} (hμ : HS.IsLaw μ)
    {X : (ι → SU N) → (ι → Lie N)} {g : (ι → SU N) → ℝ} {G : (ι → SU N) → HS.TwoForm ι N}
    (h : Wit μ X g G) {u : Lp (Fx ι N) 2 μ} (hu : (u : (ι → SU N) → Fx ι N) =ᵐ[μ] emb X g G) :
    (HS.energy μ X).toReal = Bfull μ u u := by
  rw [energy_wit hμ h hu, ENNReal.toReal_ofReal (Bfull_self_nonneg μ u)]

/-- Polarisation in the energy form. -/
theorem Bfull_polar (μ : Measure (ι → SU N)) (u v : Lp (Fx ι N) 2 μ) :
    (Bfull μ (u + v) (u + v) - Bfull μ (u - v) (u - v)) / 4 = Bfull μ u v := by
  simp only [map_add, map_sub, FunLike.coe_add, FunLike.coe_sub,
    Pi.add_apply, Pi.sub_apply]
  rw [Bfull_symm μ v u]
  ring

/-- `‖t u + s v‖² = t² ‖u‖² + 2ts ⟨u,v⟩ + s² ‖v‖²` in the energy form. -/
theorem Bfull_comb (μ : Measure (ι → SU N)) (u v : Lp (Fx ι N) 2 μ) (t s : ℝ) :
    Bfull μ (t • u + s • v) (t • u + s • v) =
      t ^ 2 * Bfull μ u u + 2 * t * s * Bfull μ u v + s ^ 2 * Bfull μ v v := by
  simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Bfull_symm μ v u]
  ring

/-- `‖u - v‖² = ‖u‖² - 2⟨u,v⟩ + ‖v‖²` in the energy form. -/
theorem Bfull_sub (μ : Measure (ι → SU N)) (u v : Lp (Fx ι N) 2 μ) :
    Bfull μ (u - v) (u - v) = Bfull μ u u - 2 * Bfull μ u v + Bfull μ v v := by
  simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]
  rw [Bfull_symm μ v u]
  ring

omit [DecidableEq ι] in
/-- `‖r u‖² = r² ‖u‖²` in the energy form. -/
theorem Bfull_smul (μ : Measure (ι → SU N)) (u : Lp (Fx ι N) 2 μ) (r : ℝ) :
    Bfull μ (r • u) (r • u) = r ^ 2 * Bfull μ u u := by
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

section Torus

variable {L : ℕ+}

/-- `‖𝖷‖²_𝓗` is the energy form at the class of `𝖷` (13:119). -/
theorem hsNorm_sq_wit {μ : Measure (Field (Torus L) (SU N))} (hμ : HS.IsLaw μ)
    {X : Field (Torus L) (SU N) → Field (Torus L) (Lie N)} {g : Field (Torus L) (SU N) → ℝ}
    {G : Field (Torus L) (SU N) → TwoForm L N} (h : Wit μ X g G) {u : Lp (Fx (Link (Torus L)) N) 2 μ}
    (hu : (u : Field (Torus L) (SU N) → Fx (Link (Torus L)) N) =ᵐ[μ] emb X g G) :
    hsNorm μ X ^ 2 = Bfull μ u u := by
  unfold hsNorm hsEnergy
  rw [Real.sq_sqrt ENNReal.toReal_nonneg, energy_toReal_wit hμ h hu]

/-- `⟨𝖷,𝖷'⟩_𝓗` is the energy form at the classes (13:119, polarisation). -/
theorem hsInner_wit {μ : Measure (Field (Torus L) (SU N))} (hμ : HS.IsLaw μ)
    {X X' : Field (Torus L) (SU N) → Field (Torus L) (Lie N)} {g g' : Field (Torus L) (SU N) → ℝ}
    {G G' : Field (Torus L) (SU N) → TwoForm L N} (h : Wit μ X g G) (h' : Wit μ X' g' G')
    {u v : Lp (Fx (Link (Torus L)) N) 2 μ}
    (hu : (u : Field (Torus L) (SU N) → Fx (Link (Torus L)) N) =ᵐ[μ] emb X g G)
    (hv : (v : Field (Torus L) (SU N) → Fx (Link (Torus L)) N) =ᵐ[μ] emb X' g' G') :
    hsInner μ X X' = Bfull μ u v := by
  haveI := hμ.1
  unfold hsInner hsEnergy
  rw [energy_toReal_wit hμ (h.add h') (ae_emb_add hu hv),
    energy_toReal_wit hμ (h.sub h') (ae_emb_sub hu hv), Bfull_polar]

end Torus

end YMFlow.M456.Proofs.CubeProblem
