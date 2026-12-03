import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R4_H1_R1
import Mathlib

/-!
# Two arithmetic inputs for the central extension estimate

H1 is the sign-valued part of the local-to-global Brauer obstruction.
H2 counts invariant square classes modulo twists and local conditions.
H3 is the finite inflation-restriction argument. It either produces
the central extension or exhibits an oversized family of cocycles for
which no pair can be corrected. Hilbert 90 rules out the latter using H1 and H2.
-/
namespace OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R4_H1_R1_H1_R1
open NumberField Module
open scoped NumberField

def H1 : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    let G := Gal(F/E)
    ∀ c : G × G → ZMod 2, (∀ g h j, c (h,j) - c (g*h,j) + c (g,h*j) - c (g,h) = 0) →
    ∃ b : G → Fˣ, ∀ σ τ : G, (b σ : F) * σ (b τ : F) =
      (if c (σ,τ) = 0 then 1 else -1) * (b (σ*τ) : F)

def H2 : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    let G := Gal(F/E)
    let good := fun y : F => (∀ φ : F →+* ℂ, 0 ≤ (φ y).re) ∧
      ∀ P : Ideal (𝓞 F), P.IsMaximal → ∃ (a b : 𝓞 F) (v : F),
      v^2*y = ((a^2 - 4*b : 𝓞 F) : F) ∧ a^2 - 4*b ∉ P
    (∀ x : E, good (algebraMap E F x) → ∃ t : F, t^2 = algebraMap E F x) →
    ∀ (I : Type) [Finite I] (y : I → F), (∀ i, y i ≠ 0) →
    (∀ i (σ : G), ∃ b : F, σ (y i) = b^2*y i) →
    4 * Nat.card {b : G → ZMod 2 // ∀ g h, b (g*h) = b g + b h} < Nat.card I →
    ∃ i j : I, i ≠ j ∧ ∃ a : E, a ≠ 0 ∧ good (algebraMap E F a * (y i * y j))

def H3 : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    let G := Gal(F/E)
    let k := ZMod 2
    ∀ (A : Submodule k (G → k)) (C : Submodule k (G × G → k))
      (D : (G → k) →ₗ[k] (G × G → k)),
    (∀ b, b ∈ A ↔ ∀ g h, b (g*h) = b g + b h) →
    (∀ c, c ∈ C ↔ ∀ g h j, c (h,j) - c (g*h,j) + c (g,h*j) - c (g,h) = 0) →
    (∀ b g h, D b (g,h) = b h - b (g*h) + b g) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsTotallyReal L)
      (_ : Algebra E L) (_ : Algebra F L) (_ : IsScalarTower E F L) (_ : IsGalois E L),
      IsPGroup 2 Gal(L/E) ∧ differentIdeal (𝓞 E) (𝓞 L) = ⊤ ∧
      (((∀ σ : Gal(L/F), σ^2 = 1 ∧ σ.restrictScalars E ∈ Subgroup.center Gal(L/E)) ∧
      2^finrank k (C.map (LinearMap.range D).mkQ) ≤ 2^(finrank k A + 2) * finrank F L) ∨
      (let J := Gal(L/E)
       let good := fun y : L => (∀ φ : L →+* ℂ, 0 ≤ (φ y).re) ∧
         ∀ P : Ideal (𝓞 L), P.IsMaximal → ∃ (a b : 𝓞 L) (v : L),
         v^2*y = ((a^2 - 4*b : 𝓞 L) : L) ∧ a^2 - 4*b ∉ P
       (∀ x : E, good (algebraMap E L x) → ∃ t : L, t^2 = algebraMap E L x) ∧
       ∃ (I : Type) (_ : Finite I) (c : I → J × J → k),
       (∀ i g h j, c i (h,j) - c i (g*h,j) + c i (g,h*j) - c i (g,h) = 0) ∧
       4 * Nat.card {b : J → k // ∀ g h, b (g*h) = b g + b h} < Nat.card I ∧
       ∀ i j : I, i ≠ j → ¬ ∃ (y : L) (b : J → L), y ≠ 0 ∧ good y ∧
       (∀ σ : J, σ y = (b σ)^2 * y) ∧ ∀ σ τ : J, b σ * σ (b τ) =
         (if c i (σ,τ) - c j (σ,τ) = 0 then 1 else -1) * b (σ*τ)))

theorem square_aux {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
    (c : Gal(F/E) × Gal(F/E) → ZMod 2) (b : Gal(F/E) → Fˣ)
    (eq : ∀ σ τ : Gal(F/E), (b σ : F) * σ (b τ : F) =
      (if c (σ,τ) = 0 then 1 else -1) * (b (σ*τ) : F)) :
    ∃ y : F, y ≠ 0 ∧ ∀ σ : Gal(F/E), σ y = (b σ : F)^2 * y := by
  let f := fun σ => b σ ^ 2
  have sign (x : ZMod 2) : (if x = 0 then (1:F) else -1)^2 = 1 := by split <;> simp
  have hf : groupCohomology.IsMulCocycle₁ f := by
    intro σ τ
    apply Units.ext
    change (↑(b (σ*τ)^2) : F) = σ (↑(b τ^2) : F) * (↑(b σ^2) : F)
    rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,map_pow,
      mul_comm,← mul_pow,eq,mul_pow,sign,one_mul]
  obtain ⟨y,hy⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf
  refine ⟨y,y.ne_zero,fun σ => ?_⟩
  have he := congrArg Units.val (div_eq_iff_eq_mul.mp (hy σ))
  change σ (y:F) = (↑(b σ^2):F) * (y:F) at he
  simpa only [Units.val_pow_eq_pow_val] using he

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R4_H1_R1.H1 := by
  intro split count dich E F _ _ _ _ _ _ _ _ base pg ur
  dsimp only
  intro A C D ha hc hd
  obtain ⟨L,fL,nL,rL,aL,bL,tL,gL,pL,uL,h⟩ := dich E F base pg ur A C D ha hc hd
  rcases h with success|⟨full,I,fin,c,hc,big,bad⟩
  · exact ⟨L,fL,nL,rL,aL,bL,tL,gL,pL,uL,success⟩
  choose b hb using fun i => split E L base pL uL (c i) (hc i)
  choose y nz sq using fun i => square_aux (c i) (b i) (hb i)
  obtain ⟨i,j,ne,a,na,good⟩ := count E L base pL uL full I y nz
    (fun i σ => ⟨_,sq i σ⟩) big
  apply False.elim
  apply bad i j ne
  refine ⟨_,fun σ => (b i σ : L) * (b j σ : L),?_,good,?_,?_⟩
  · exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap E L).injective).mpr na) (mul_ne_zero (nz i) (nz j))
  · intro σ
    rw [map_mul,σ.commutes,map_mul,sq,sq]
    ring
  intro σ τ
  have sign (x y : ZMod 2) : (if x-y = 0 then (1:L) else -1) =
      (if x = 0 then (1:L) else -1) * (if y = 0 then (1:L) else -1) := by
    have cases2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases cases2 x with rfl|rfl <;> rcases cases2 y with rfl|rfl <;> simp
  rw [map_mul,sign,mul_mul_mul_comm,hb,hb,mul_mul_mul_comm]

end OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R4_H1_R1_H1_R1
