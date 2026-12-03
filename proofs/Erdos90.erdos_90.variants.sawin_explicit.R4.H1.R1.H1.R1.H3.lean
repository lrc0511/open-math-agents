import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R4_H1_R1_H1_R1
import Mathlib

/-!
A finite-dimensional Golod–Shafarevich argument. For a minimal presentation
the first differential takes each filtration level onto the next one.
The relation map raises the filtration at least once. Rank–nullity on the
two maps suffices, with no infinite series or profinite completion.
-/
namespace SawinGS
open Module LinearMap

theorem growth_contradiction {d r N : ℕ} (hd : 2 ≤ d) (hr : 4*r ≤ d^2)
    (a : ℕ → ℕ) (zero : a 0 = 0) (pos : 0 < a 1) (bound : ∀ n, a n ≤ N)
    (step : ∀ n, d * a (n+1) + 1 ≤ a (n+2) + r * a n) : False := by
  have grow (n : ℕ) : d * a n + 2 ≤ 2 * a (n+1) := by
    induction n with
    | zero => rw [zero,mul_zero,zero_add,zero_add]; exact Nat.le_mul_of_pos_right 2 pos
    | succ n ih =>
      have s := step n
      have le : 2 * r * a n ≤ d * a (n+1) := by
        have x := Nat.mul_le_mul_right (a n) hr
        have y := Nat.mul_le_mul_left d ih
        nlinarith only [x,y,Nat.zero_le d]
      change d * a (n+1) + 2 ≤ 2 * a (n+2)
      nlinarith only [s,le]
  have lower (n : ℕ) : n ≤ a n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have t := grow n
      have := Nat.mul_le_mul_right (a n) hd
      omega
  exact (Nat.not_succ_le_self N) ((lower (N+1)).trans (bound _))

theorem rank_budget {t s d r : ℕ} (count : 4*(t+s+1) ≤ (t-1)^2)
    (lo : t-1 ≤ d) (hi : r ≤ d+s+2) : 2 ≤ d ∧ 4*r ≤ d^2 := by
  have h : 4 ≤ t-1 := by
    by_contra! h
    have hm := Nat.pow_le_pow_left (show t-1 ≤ 3 by omega) 2
    have h2 : 2 ≤ t := by
      by_contra! h2
      have z : t-1 = 0 := by omega
      rw [z] at count
      omega
    omega
  constructor
  · omega
  · have key := Nat.mul_le_mul (Nat.sub_le_sub_right lo 2) (Nat.sub_le_sub_right lo 2)
    have eq : t - 1 - 2 + 2 = t - 1 := by omega
    have eq' : d - 2 + 2 = d := by omega
    have et : t = (t-1) + 1 := by omega
    nlinarith

section Linear
variable {k A B : Type*} [Field k] [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    [AddCommGroup B] [Module k B] [FiniteDimensional k B]

theorem map_dim (f : A →ₗ[k] B) (V : Submodule k A) :
    finrank k (V.map f) + finrank k (V ⊓ f.ker : Submodule k A) = finrank k V := by
  have h := (f.domRestrict V).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq, Submodule.range_subtype] at h
  exact h

theorem pi_dim (n : ℕ) (V : Submodule k A) :
    finrank k (Submodule.pi Set.univ (fun _ : Fin n => V)) = n * finrank k V := by
  let e : (Submodule.pi Set.univ (fun _ : Fin n => V)) ≃ₗ[k] (Fin n → V) :=
    { toFun := fun x i => ⟨x.val i, Submodule.mem_pi.mp x.property i (Set.mem_univ i)⟩
      invFun := fun y => ⟨fun i => (y i).val, Submodule.mem_pi.mpr fun i _ => (y i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp

theorem map_loss (g : A →ₗ[k] B) (V : Submodule k A) :
    finrank k g.range + finrank k V ≤ finrank k (V.map g) + finrank k A := by
  have h := map_dim g V
  have h' := g.finrank_range_add_finrank_ker
  have hi := Submodule.finrank_mono (show V ⊓ g.ker ≤ g.ker from inf_le_right)
  omega

theorem filtered_relation_bound {d r : ℕ} (hd : 2 ≤ d)
    (f : (Fin d → A) →ₗ[k] A) (g : (Fin r → A) →ₗ[k] (Fin d → A))
    (ex : f.ker = g.range) (V : ℕ → Submodule k A)
    (top : V 0 = ⊤) (proper : V 1 ≠ ⊤)
    (first : ∀ n, (Submodule.pi Set.univ (fun _ : Fin d => V n)).map f = V (n+1))
    (second : ∀ n, (Submodule.pi Set.univ (fun _ : Fin r => V n)).map g ≤
      Submodule.pi Set.univ (fun _ : Fin d => V (n+1))) :
    d^2 < 4*r := by
  by_contra! hr
  let a (n : ℕ) := finrank k (A ⧸ V n)
  have dim (n : ℕ) : a n + finrank k (V n) = finrank k A :=
    (V n).finrank_quotient_add_finrank
  have init : a 0 = 0 := by
    have h := dim 0
    rw [top, finrank_top] at h
    omega
  have pos : 0 < a 1 := by
    have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
    rw [finrank_top] at h
    have := dim 1
    omega
  have rank (j : ℕ) : finrank k (Fin j → A) = j * finrank k A := by
    rw [Module.finrank_pi_fintype]; simp
  have initial := f.finrank_range_add_finrank_ker
  have fst := first 0
  rw [top, Submodule.pi_top, Submodule.map_top, zero_add] at fst
  rw [fst, ex, rank] at initial
  refine growth_contradiction (N := finrank k A) hd hr a init pos (fun n => ?_) ?_
  · have := dim n
    omega
  intro n
  let X := Submodule.pi Set.univ (fun _ : Fin d => V (n+1))
  let Y := Submodule.pi Set.univ (fun _ : Fin r => V n)
  have h := map_dim f X
  rw [show X.map f = V (n+2) from first (n+1), ex, show finrank k X = _ from pi_dim d (V (n+1))] at h
  have q := map_loss g Y
  rw [show finrank k Y = _ from pi_dim r (V n), rank] at q
  have inc : Y.map g ≤ X ⊓ g.range := le_inf (second n)
    ((Submodule.map_mono le_top).trans_eq (Submodule.map_top g))
  have m := Submodule.finrank_mono inc
  have left := congrArg (d * ·) (dim (n+1))
  have right := congrArg (r * ·) (dim n)
  simp only [Nat.mul_add] at left right
  have u := dim 1
  have v := dim (n+2)
  linarith only [initial,h,q,m,left,right,u,v,pos]

end Linear

end SawinGS

/-! Finite Golod–Shafarevich inequality for an augmented algebra.
The two differentials are linear over the algebra, which may be
noncommutative. Filtration compatibility is proved here. -/
namespace SawinGS
open Module LinearMap
variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

theorem entries_mul {d : ℕ} (f : (Fin d → A) →ₗ[A] A)
    (W I : Submodule k A) (hi : ∀ x, f x ∈ I)
    (x : Fin d → A) (hx : ∀ i, x i ∈ W) : f x ∈ W * I := by
  have decomp : (∑ i, x i • (Pi.single i (1:A) : Fin d → A)) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← decomp, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul, smul_eq_mul]
  exact Submodule.mul_mem_mul (hx i) (hi _)

theorem algebra_relation_bound (k : Type*) [Field k] [Algebra k A] [FiniteDimensional k A]
    {d r : ℕ} (hd : 2 ≤ d)
    (f : (Fin d → A) →ₗ[A] A) (g : (Fin r → A) →ₗ[A] (Fin d → A))
    (ex : f.ker = g.range) (proper : (1:A) ∉ f.range)
    (right : ∀ x y, f x * y ∈ f.range)
    (minimal : ∀ x ∈ f.ker, ∀ i, x i ∈ f.range) : d^2 < 4*r := by
  let I := (f.restrictScalars k).range
  let V (n : ℕ) : Submodule k A := ⊤ * I^n
  have init : V 0 = ⊤ := by simp [V]
  have next (n : ℕ) : V (n+1) = V n * I := by unfold V; rw [pow_succ,mul_assoc]
  have closed (n : ℕ) (x : A) (hx : x ∈ V n) (y : A) : x * y ∈ V n := by
    cases n with
    | zero => rw [init]; trivial
    | succ n =>
      rw [next] at hx ⊢
      refine Submodule.mul_induction_on (C := fun z => z * y ∈ V n * I) hx ?_ ?_
      · intro a ha b hb
        obtain ⟨z,rfl⟩ := hb
        rw [mul_assoc a]
        exact Submodule.mul_mem_mul (M := V n) (N := I) ha (right z y)
      · intro a b ha hb
        rw [add_mul]
        exact Submodule.add_mem _ ha hb
  have first (n : ℕ) :
      (Submodule.pi Set.univ (fun _ : Fin d => V n)).map (f.restrictScalars k) = V (n+1) := by
    rw [next]
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact entries_mul f (V n) I (fun t => ⟨t,rfl⟩) x (fun i => Submodule.mem_pi.mp hx i trivial)
    · apply Submodule.mul_le.mpr
      rintro a ha _ ⟨x,rfl⟩
      refine ⟨a • x, Submodule.mem_pi.mpr (fun i _ => closed n a ha (x i)), ?_⟩
      exact map_smul f a x
  refine filtered_relation_bound hd (f.restrictScalars k) (g.restrictScalars k) ?_ V init ?_ first ?_
  · rw [ker_restrictScalars, range_restrictScalars, ex]
  · have eq := first 0
    rw [init,Submodule.pi_top,Submodule.map_top,zero_add] at eq
    intro h
    apply proper
    change (1:A) ∈ (f.restrictScalars k).range
    rw [eq,h]
    trivial
  intro n
  rintro _ ⟨x,hx,rfl⟩
  apply Submodule.mem_pi.mpr
  intro i _
  rw [next]
  let fi : (Fin r → A) →ₗ[A] A := (LinearMap.proj i).comp g
  exact entries_mul fi (V n) I (fun y => minimal (g y) (by rw [ex]; exact ⟨y,rfl⟩) i)
    x (fun j => Submodule.mem_pi.mp hx j trivial)


end SawinGS

/-! Minimal free covers over a finite 2-group algebra, constructed by
taking a basis of the invariant part of the dual. -/
noncomputable section
namespace SawinGS
open Module LinearMap
abbrev K := ZMod 2
abbrev RingOf (G : Type) [Group G] := MonoidAlgebra K G

variable {G : Type} [Group G]
def aug (G : Type) [Group G] : RingOf G →ₐ[K] K := MonoidAlgebra.lift K K G 1

theorem aug_of (g : G) : aug G (MonoidAlgebra.of K G g) = 1 := by
  rw [aug,MonoidAlgebra.lift_of]; rfl

variable (G) (V : Type) [AddCommGroup V] [Module K V] [Module (RingOf G) V]

def invariantDual : Submodule K (Dual K V) where
  carrier := {φ | ∀ (a : RingOf G) (x : V), φ (a • x) = aug G a * φ x}
  add_mem' := by
    intro f g hf hg a x
    simp only [LinearMap.add_apply,hf a x,hg a x,mul_add]
  zero_mem' := by intro a x; simp
  smul_mem' := by
    intro b φ h a x
    simp only [LinearMap.smul_apply, smul_eq_mul, h a x]
    ring

variable {G V} [IsScalarTower K (RingOf G) V] [SMulCommClass K (RingOf G) V]

theorem invariant_iff (φ : Dual K V) :
    φ ∈ invariantDual G V ↔ ∀ (g : G) (x : V), φ (MonoidAlgebra.of K G g • x) = φ x := by
  constructor
  · intro h g x
    rw [h,aug_of,one_mul]
  intro h a x
  induction a using MonoidAlgebra.induction_on with
  | of g => rw [h,aug_of,one_mul]
  | add a b ha hb => rw [add_smul,map_add,ha,hb,map_add,add_mul]
  | smul c a ha => rw [smul_assoc,map_smul,ha,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]

variable [FiniteDimensional K V]

theorem invariant_separator (pgroup : IsPGroup 2 G) (U : Submodule (RingOf G) V) (proper : U ≠ ⊤) :
    ∃ φ : invariantDual G V, φ ≠ 0 ∧ ∀ x ∈ U, φ.val x = 0 := by
  classical
  let W := U.restrictScalars K
  let D := W.dualAnnihilator
  have proper' : W ≠ ⊤ := fun h => proper (top_unique fun x _ =>
    show x ∈ W from h.symm ▸ (show x ∈ (⊤ : Submodule K V) from trivial))
  have dim : 0 < finrank K D := by
    have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper')
    rw [finrank_top] at h
    have eq : finrank K W + finrank K D = finrank K V :=
      Subspace.finrank_add_finrank_dualAnnihilator_eq W
    omega
  have card : Nat.card D = 2 ^ finrank K D := by
    rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card, ZMod.card]
  letI : Finite D := Nat.finite_of_card_ne_zero (card ▸ pow_ne_zero _ (by decide))
  let act (g : G) (φ : D) : D :=
    ⟨{ toFun := fun x => φ.val (MonoidAlgebra.of K G g⁻¹ • x)
       map_add' := by intros; rw [smul_add,map_add]
       map_smul' := by
         intro c x
         rw [← smul_comm c, map_smul]; rfl },
     by
       apply (Submodule.mem_dualAnnihilator _).mpr
       intro x hx
       exact (Submodule.mem_dualAnnihilator _).mp φ.property _ (U.smul_mem _ hx)⟩
  letI : MulAction G D :=
    { smul := act
      one_smul := by
        intro φ
        apply Subtype.ext
        ext x
        change φ.val (MonoidAlgebra.of K G (1:G)⁻¹ • x) = φ.val x
        rw [inv_one,map_one,one_smul]
      mul_smul := by
        intro g h φ
        apply Subtype.ext
        ext x
        change φ.val (MonoidAlgebra.of K G (g*h)⁻¹ • x) =
          φ.val (MonoidAlgebra.of K G h⁻¹ • MonoidAlgebra.of K G g⁻¹ • x)
        rw [mul_inv_rev,map_mul,mul_smul] }
  have hz : (0:D) ∈ MulAction.fixedPoints G D := by
    intro g
    apply Subtype.ext
    ext x
    rfl
  obtain ⟨φ,hfix,ne⟩ := pgroup.exists_fixed_point_of_prime_dvd_card_of_fixed_point D
    (by rw [card]; exact dvd_pow_self _ dim.ne') hz
  have hφ : φ.val ∈ invariantDual G V := by
    apply (invariant_iff _).mpr
    intro g x
    have eq := congrArg (fun t : D => t.val x) (hfix g⁻¹)
    change φ.val (MonoidAlgebra.of K G (g⁻¹)⁻¹ • x) = φ.val x at eq
    rwa [inv_inv] at eq
  refine ⟨⟨φ.val,hφ⟩, fun h => ne (Subtype.ext ?_),
    fun x hx => (Submodule.mem_dualAnnihilator _).mp φ.property x hx⟩
  exact (congrArg Subtype.val h).symm


end SawinGS
end

namespace SawinGS
open Module LinearMap
variable {G : Type} [Group G] (V : Type) [AddCommGroup V] [Module K V]
  [Module (RingOf G) V] [IsScalarTower K (RingOf G) V] [SMulCommClass K (RingOf G) V]
  [FiniteDimensional K V]

theorem free_cover (pgroup : IsPGroup 2 G) :
    ∃ f : (Fin (finrank K (invariantDual G V)) → RingOf G) →ₗ[RingOf G] V,
      Function.Surjective f ∧ ∀ x ∈ f.ker, ∀ i, aug G (x i) = 0 := by
  classical
  let D := invariantDual G V
  let d := finrank K D
  let b := Module.finBasis K D
  have vectors (i : Fin d) : ∃ v : V, ∀ φ : D, φ.val v = b.repr φ i := by
    obtain ⟨ψ,hψ⟩ := (Subspace.dualRestrict_surjective (W := D)) (b.coord i)
    obtain ⟨v,hv⟩ := (Module.evalEquiv K V).surjective ψ
    refine ⟨v,fun φ => ?_⟩
    rw [← hv] at hψ
    exact LinearMap.congr_fun hψ φ
  choose v hv using vectors
  let f := Fintype.linearCombination (RingOf G) v
  refine ⟨f, LinearMap.range_eq_top.mp ?_, ?_⟩
  · by_contra bad
    obtain ⟨φ,nz,van⟩ := invariant_separator pgroup f.range bad
    apply nz
    apply b.ext_elem
    intro i
    rw [← hv i, map_zero, Finsupp.zero_apply]
    apply van
    exact ⟨Pi.single i 1, by simp [f, Fintype.linearCombination_apply_single]⟩
  · intro x hx i
    have eq := congrArg (b i).val (LinearMap.mem_ker.mp hx)
    rw [map_zero, show f x = ∑ j, x j • v j from Fintype.linearCombination_apply _ _ _, map_sum] at eq
    have term (j : Fin d) : (b i).val (x j • v j) = aug G (x j) * (b.repr (b i)) j := by
      rw [(b i).property, hv]
    simp only [term, Module.Basis.repr_self, Finsupp.single_apply] at eq
    simpa using eq


end SawinGS

/-! The relation module and explicit inhomogeneous cocycles with trivial
coefficients. All auxiliary cochain spaces use ordinary finite functions. -/
noncomputable section
namespace SawinGS
open Module LinearMap
variable {G : Type} [Group G]

abbrev basisElt (g : G) := MonoidAlgebra.of K G g

def extend (b : G → K) : RingOf G →ₗ[K] K :=
  (Finsupp.linearCombination K b).comp (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

theorem extend_basis (b : G → K) (g : G) : extend b (basisElt g) = b g := by
  change Finsupp.linearCombination K b (Finsupp.single g 1) = _
  rw [Finsupp.linearCombination_single,one_smul]

def twoCycles (G : Type) [Group G] : Submodule K (G × G → K) where
  carrier := {c | ∀ g h j, c (h,j) - c (g*h,j) + c (g,h*j) - c (g,h) = 0}
  add_mem' := by
    intro c e hc he g h j
    simp only [Pi.add_apply]
    linear_combination hc g h j + he g h j
  zero_mem' := by intros g h j; simp
  smul_mem' := by
    intro a c hc g h j
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination a * hc g h j

def boundary (G : Type) [Group G] : (G → K) →ₗ[K] (G × G → K) where
  toFun b p := b p.2 - b (p.1*p.2) + b p.1
  map_add' := by intros; ext p; simp; ring
  map_smul' := by intros; ext p; simp; ring

def hTwo (G : Type) [Group G] : ℕ :=
  finrank K ((twoCycles G).map (LinearMap.range (boundary G)).mkQ)

variable {d : ℕ} (f : (Fin d → RingOf G) →ₗ[RingOf G] RingOf G)
  (t : G → (Fin d → RingOf G)) (lift : ∀ g, f (t g) = basisElt g - 1)

include lift in
theorem rel_mem (g h : G) : basisElt g • t h - t (g*h) + t g ∈ f.ker := by
  rw [mem_ker,map_add,map_sub,map_smul,lift,lift,lift,smul_eq_mul]
  unfold basisElt
  rw [map_mul]
  noncomm_ring

def rel (lift : ∀ g, f (t g) = basisElt g - 1) (g h : G) : f.ker :=
  ⟨_,rel_mem f t lift g h⟩

def relCochain (lift : ∀ g, f (t g) = basisElt g - 1) :
    invariantDual G f.ker →ₗ[K] (G × G → K) where
  toFun φ p := φ.val (rel f t lift p.1 p.2)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

include lift in
theorem rel_cocycle (φ : invariantDual G f.ker) : relCochain f t lift φ ∈ twoCycles G := by
  intro g h j
  have iden : basisElt g • rel f t lift h j - rel f t lift (g*h) j +
      rel f t lift g (h*j) - rel f t lift g h = 0 := by
    apply Subtype.ext
    change basisElt g • (basisElt h • t j - t (h*j) + t h) -
      (basisElt (g*h) • t j - t (g*h*j) + t (g*h)) +
      (basisElt g • t (h*j) - t (g*(h*j)) + t g) -
      (basisElt g • t h - t (g*h) + t g) = 0
    unfold basisElt
    rw [smul_add,smul_sub,map_mul,mul_smul,mul_assoc]
    abel
  have e := congrArg φ.val iden
  rw [map_sub,map_add,map_sub,φ.property,aug_of,one_mul,map_zero] at e
  exact e

theorem extension_zero (minimal : ∀ x ∈ f.ker, ∀ i, aug G (x i) = 0)
    (z : Dual K (Fin d → RingOf G)) (inv : z ∈ invariantDual G (Fin d → RingOf G))
    (x : f.ker) : z x = 0 := by
  have decomp : (∑ i, x.val i • (Pi.single i (1:RingOf G) : Fin d → RingOf G)) = x.val := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← decomp,map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [inv, minimal _ x.property i, zero_mul]


end SawinGS
end

/-! Inject invariant functionals on the first relation module into
second cohomology. Vanishing means the functional extends invariantly to
the free module, where minimality forces its restriction to be zero. -/
namespace SawinGS
open Module LinearMap
variable {G : Type} [Group G] {d : ℕ}
    (f : (Fin d → RingOf G) →ₗ[RingOf G] RingOf G)
    (t : G → (Fin d → RingOf G)) (lift : ∀ g, f (t g) = basisElt g - 1)
    (zero : ∀ x, aug G (f x) = 0)

include lift zero in
theorem invariant_lift (z : Dual K (Fin d → RingOf G))
    (kerInv : ∀ (g : G) (x : f.ker), z (basisElt g • x.val) = z x.val)
    (basisInv : ∀ g h : G, z (basisElt g • t h) = z (t h)) :
    z ∈ invariantDual G (Fin d → RingOf G) := by
  apply (invariant_iff z).mpr
  intro g x
  have step (a : RingOf G) : ∃ y, z (basisElt g • y) = z y ∧
      f y = a - aug G a • (1:RingOf G) := by
    induction a using MonoidAlgebra.induction_on with
    | of h => exact ⟨t h, basisInv g h, by rw [aug_of,one_smul]; exact lift h⟩
    | add a b ha hb =>
      obtain ⟨u,hu,eu⟩ := ha
      obtain ⟨v,hv,ev⟩ := hb
      refine ⟨u+v,by rw [smul_add,map_add,hu,hv,map_add],?_⟩
      rw [map_add,eu,ev,map_add,add_smul]
      abel
    | smul c a ha =>
      obtain ⟨u,hu,eu⟩ := ha
      refine ⟨c • u,by rw [← smul_comm c,map_smul,hu,map_smul],?_⟩
      change (f.restrictScalars K) (c • u) = _
      rw [map_smul,show (f.restrictScalars K) u = _ from eu,map_smul,smul_sub,smul_smul,smul_eq_mul]
  obtain ⟨y,hy,fy⟩ := step (f x)
  rw [zero,zero_smul,sub_zero] at fy
  have h := kerInv g ⟨x-y,by rw [mem_ker,map_sub,fy,sub_self]⟩
  change z (basisElt g • (x-y)) = z (x-y) at h
  rw [smul_sub,map_sub,map_sub,hy] at h
  exact sub_left_inj.mp h

include lift zero in
theorem rel_boundary_zero (minimal : ∀ x ∈ f.ker, ∀ i, aug G (x i) = 0)
    (φ : invariantDual G f.ker) (b : G → K)
    (cob : boundary G b = relCochain f t lift φ) : φ = 0 := by
  obtain ⟨ell,he⟩ := (Subspace.dualRestrict_surjective (W := f.ker.restrictScalars K)) φ.val
  have e (x : f.ker) : ell x.val = φ.val x := LinearMap.congr_fun he x
  let c : G → K := fun g => b g - ell (t g)
  let z := ell + (extend c).comp (f.restrictScalars K)
  have ez (x : f.ker) : z x.val = φ.val x := by
    change ell x.val + extend c (f x.val) = _
    rw [e,mem_ker.mp x.property,map_zero,add_zero]
  have delta (g h : G) :
      z (basisElt g • t h) - z (t (g*h)) + z (t g) = b h - b (g*h) + b g := by
    rw [← map_sub,← map_add]
    exact (ez (rel f t lift g h)).trans (congrFun cob (g,h)).symm
  have e1 : c 1 = 0 := by
    have heq : ell (t 1) = b 1 := by
      have w := (e (rel f t lift 1 1)).trans (congrFun cob (1,1)).symm
      change ell (basisElt (1:G) • t 1 - t (1*1) + t 1) = b 1 - b (1*1) + b 1 at w
      rw [show basisElt (1:G) = 1 from map_one _, one_smul, one_mul, sub_self, zero_add,
        sub_self,zero_add] at w
      exact w
    exact sub_eq_zero.mpr heq.symm
  have eval (g : G) : z (t g) = b g := by
    change ell (t g) + extend c (f (t g)) = _
    have one : extend c 1 = 0 := by
      rw [← show basisElt (1:G) = 1 from map_one _,extend_basis,e1]
    rw [lift,map_sub,extend_basis,one,sub_zero]
    exact add_sub_cancel _ _
  have inv : z ∈ invariantDual G (Fin d → RingOf G) := by
    apply invariant_lift f t lift zero
    · intro g x
      have h := ez (basisElt g • x)
      rw [φ.property,aug_of,one_mul] at h
      exact h.trans (ez x).symm
    · intro g h
      have eq := delta g h
      rw [eval,eval] at eq
      rw [eval]
      exact sub_left_inj.mp (add_right_cancel eq)
  apply Subtype.ext
  ext x
  exact (ez x).symm.trans (extension_zero f minimal z inv x)

include lift zero in
theorem relation_dim_le [Finite G] (minimal : ∀ x ∈ f.ker, ∀ i, aug G (x i) = 0) :
    finrank K (invariantDual G f.ker) ≤ hTwo G := by
  let q := (boundary G).range.mkQ
  let p := q.comp (relCochain f t lift)
  have hi : Function.Injective p := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro φ h
    have hz : q (relCochain f t lift φ) = 0 := h
    obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero (boundary G).range).mp hz
    exact rel_boundary_zero f t lift zero minimal φ b hb
  rw [← LinearMap.finrank_range_of_inj hi]
  apply Submodule.finrank_mono
  rintro _ ⟨φ,rfl⟩
  exact ⟨_,rel_cocycle f t lift φ,rfl⟩


end SawinGS

/-! Golod–Shafarevich for finite 2-groups, with dimensions defined using
ordinary cocycles and coboundaries for the trivial module over F₂. -/
noncomputable section
namespace SawinGS
open Module LinearMap
variable {G : Type} [Group G]

def characters (G : Type) [Group G] : Submodule K (G → K) where
  carrier := {b | ∀ g h, b (g*h) = b g + b h}
  add_mem' := by
    intro b c hb hc x y
    simp only [Pi.add_apply,hb x y,hc x y]; ring
  zero_mem' := by intro x y; simp
  smul_mem' := by intro a b hb x y; simp only [Pi.smul_apply,hb x y,smul_add]

def hOne (G : Type) [Group G] := finrank K (characters G)

theorem derivation (b : characters G) (a x : RingOf G) :
    extend b.val (a*x) = aug G a * extend b.val x + extend b.val a * aug G x := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    induction x using MonoidAlgebra.induction_on with
    | of h =>
      change extend b.val (basisElt g * basisElt h) = _
      rw [← map_mul, aug_of, aug_of, one_mul, mul_one]
      change extend b.val (basisElt (g*h)) = extend b.val (basisElt h) + extend b.val (basisElt g)
      rw [extend_basis,extend_basis,extend_basis,b.property,add_comm]
    | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add,map_add]; ring
    | smul c x hx => rw [mul_smul_comm,map_smul,hx,map_smul,map_smul]; simp only [smul_eq_mul]; ring
  | add a b ha hb => rw [add_mul,map_add,ha,hb,map_add,map_add]; ring
  | smul c a ha => rw [smul_mul_assoc,map_smul,ha,map_smul,map_smul]; simp only [smul_eq_mul]; ring

abbrev augIdeal (G : Type) [Group G] := RingHom.ker (aug G)

theorem chars_le [Finite G] :
    hOne G ≤ finrank K (invariantDual G (augIdeal G)) := by
  let I := augIdeal G
  let L (b : characters G) := (extend b.val).comp (I.restrictScalars K).subtype
  have inv (b : characters G) : L b ∈ invariantDual G I := by
    intro a x
    change extend b.val (a*x.val) = aug G a * extend b.val x.val
    rw [derivation,RingHom.mem_ker.mp x.property,mul_zero,add_zero]
  have eval (b : characters G) (g : G) :
      L b ⟨basisElt g - 1,by change basisElt g - 1 ∈ I; rw [RingHom.mem_ker,map_sub,aug_of,map_one,sub_self]⟩ = b.val g := by
    have h : b.val 1 = 0 := by
      have e := b.property 1 1
      rw [one_mul] at e
      exact (add_left_cancel (show b.val 1 + b.val 1 = b.val 1 + 0 by rw [← e,add_zero]))
    change extend b.val (basisElt g - 1) = _
    rw [map_sub,extend_basis,← show basisElt (1:G) = 1 from map_one _,extend_basis,h,sub_zero]
  have eq (b c : characters G) (h : L b = L c) : b = c := by
    apply Subtype.ext
    funext g
    rw [← eval b g,h,eval]
  have add (b c : characters G) : extend (b+c).val = extend b.val + extend c.val := by
    ext g
    simp [extend, MonoidAlgebra.coeff_single]
  have smul (a : K) (b : characters G) : extend (a • b).val = a • extend b.val := by
    ext g
    simp [extend, MonoidAlgebra.coeff_single]
  let e : characters G →ₗ[K] invariantDual G I :=
    { toFun := fun b => ⟨L b,inv b⟩
      map_add' := by
        intro b c
        apply Subtype.ext
        change (extend (b+c).val).comp _ = _
        rw [add]; rfl
      map_smul' := by
        intro a b
        apply Subtype.ext
        change (extend (a • b).val).comp _ = _
        rw [smul]; rfl }
  exact LinearMap.finrank_le_finrank_of_injective (f := e)
    (fun b c h => eq b c (congrArg Subtype.val h))

theorem finite_two_group [Finite G] (pg : IsPGroup 2 G) (hd : 2 ≤ hOne G) :
    (hOne G)^2 < 4*hTwo G := by
  let I := augIdeal G
  let d := finrank K (invariantDual G I)
  obtain ⟨F,sur,minF⟩ := free_cover I pg
  let f : (Fin d → RingOf G) →ₗ[RingOf G] RingOf G := I.subtype.comp F
  have range : f.range = I := by
    rw [show f = I.subtype.comp F from rfl, range_comp_of_range_eq_top _ (range_eq_top.mpr sur),
      Submodule.range_subtype]
  have minimal : ∀ x ∈ f.ker, ∀ i, aug G (x i) = 0 := by
    intro x hx
    exact minF x (show F x = 0 from Subtype.ext (mem_ker.mp hx))
  have zero (x) : aug G (f x) = 0 := (F x).property
  have exists_t (g : G) : ∃ y, f y = basisElt g - 1 := by
    change basisElt g - 1 ∈ f.range
    rw [range,RingHom.mem_ker,map_sub,aug_of,map_one,sub_self]
  choose t lift using exists_t
  letI : FiniteDimensional K f.ker := inferInstanceAs (FiniteDimensional K (f.ker.restrictScalars K))
  obtain ⟨B,surB,_⟩ := free_cover f.ker pg
  have ex : f.ker = (f.ker.subtype.comp B).range := by
    rw [range_comp_of_range_eq_top _ (range_eq_top.mpr surB),Submodule.range_subtype]
  have proper : (1:RingOf G) ∉ f.range := by rw [range,RingHom.mem_ker,map_one]; exact one_ne_zero
  have right (x y) : f x * y ∈ f.range := by rw [range,RingHom.mem_ker,map_mul,zero,zero_mul]
  have le : hOne G ≤ d := chars_le
  exact lt_of_le_of_lt (Nat.pow_le_pow_left le 2)
    ((algebra_relation_bound K (hd.trans le) f _ ex proper right
      (by rw [range]; exact minimal)).trans_le
      (Nat.mul_le_mul_left 4 (relation_dim_le f t lift zero minimal)))


end SawinGS
end

/-! The finite inflation–restriction dimension formula, using ordinary
inhomogeneous cochains. Primitives need not be normalized at the identity. -/
noncomputable section
namespace SawinGS
open Module LinearMap
variable {G J : Type} [Group G] [Group J]

theorem boundary_ker (G : Type) [Group G] : (boundary G).ker = characters G := by
  ext b
  rw [mem_ker]
  change boundary G b = 0 ↔ ∀ g h, b (g*h) = b g + b h
  constructor
  · intro eq x y
    have h : b y - b (x*y) + b x = 0 := congrFun eq (x,y)
    linear_combination -h
  intro h
  ext ⟨x,y⟩
  change b y - b (x*y) + b x = 0
  rw [h]
  abel

theorem boundary_sub (G : Type) [Group G] : (boundary G).range ≤ twoCycles G := by
  rintro _ ⟨b,rfl⟩ x y z
  simp only [boundary,LinearMap.coe_mk,AddHom.coe_mk,mul_assoc]
  abel

theorem cochain_dim (G : Type) [Group G] [Finite G] :
    hTwo G + finrank K (G → K) = finrank K (twoCycles G) + hOne G := by
  have h := map_dim (boundary G).range.mkQ (twoCycles G)
  rw [Submodule.ker_mkQ,inf_eq_right.mpr (boundary_sub G)] at h
  have p := (boundary G).finrank_range_add_finrank_ker
  rw [boundary_ker] at p
  unfold hTwo hOne
  omega

variable (π : J →* G)

def pull : (G × G → K) →ₗ[K] (J × J → K) where
  toFun c q := c (π q.1,π q.2)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def inflated := (twoCycles G).map (pull π)
def inflationRank := finrank K ((inflated π).map (boundary J).range.mkQ)
def primitives := (inflated π).comap (boundary J)

theorem pull_injective (sur : Function.Surjective π) : Function.Injective (pull π) := by
  intro a b eq
  ext ⟨x,y⟩
  obtain ⟨u,rfl⟩ := sur x
  obtain ⟨v,rfl⟩ := sur y
  exact congrFun eq (u,v)

theorem inflation_dimension [Finite G] [Finite J] (sur : Function.Surjective π) :
    inflationRank π + finrank K (primitives π) = finrank K (twoCycles G) + hOne J := by
  have h := map_dim (pull π) (twoCycles G)
  rw [LinearMap.ker_eq_bot.mpr (pull_injective π sur),inf_eq_right.mpr bot_le,finrank_bot,add_zero] at h
  have i := map_dim (boundary J).range.mkQ (inflated π)
  rw [Submodule.ker_mkQ] at i
  have l : (boundary J).ker ≤ primitives π := by
    intro x hx
    change boundary J x ∈ inflated π
    rw [mem_ker.mp hx]
    exact zero_mem _
  have j := map_dim (boundary J) (primitives π)
  rw [inf_eq_right.mpr l,boundary_ker] at j
  have e : (primitives π).map (boundary J) = inflated π ⊓ (boundary J).range := by
    rw [primitives,Submodule.map_comap_eq,inf_comm]
  rw [e] at j
  change finrank K (inflated π) = _ at h
  unfold hOne inflationRank
  omega

theorem prim_rule (b : primitives π) (x y : J) (hy : π y = 1) :
    b.val (x*y) = b.val x + (b.val y - b.val 1) ∧
    b.val (y*x) = b.val x + (b.val y - b.val 1) := by
  obtain ⟨c,_,eq⟩ := (show boundary J b.val ∈ inflated π from b.property)
  have h (u v : J) : c (π u,π v) = b.val v - b.val (u*v) + b.val u := congrFun eq (u,v)
  have a := h x y
  have d := h y x
  have i := h x 1
  have j := h 1 x
  rw [hy] at a d
  rw [map_one,mul_one] at i
  rw [map_one,one_mul] at j
  constructor
  · linear_combination a - i
  · linear_combination d - j


end SawinGS
end

/-! The restriction of primitives to the kernel cuts out a central
elementary quotient. Its dimension accounts for the full inflation loss. -/
noncomputable section
namespace SawinGS
open Module LinearMap
variable {G J : Type} [Group G] [Group J] (π : J →* G)

def evaluateN (n : π.ker) : Dual K (primitives π) where
  toFun b := b.val n.val - b.val 1
  map_add' := by
    intro b c
    change b.val _ + c.val _ - (b.val _ + c.val _) = _
    abel
  map_smul' := by
    intro a b
    exact (mul_sub a (b.val n.val) (b.val 1)).symm

theorem eval_mul (m n : π.ker) : evaluateN π (m*n) = evaluateN π m + evaluateN π n := by
  ext b
  change b.val (m.val*n.val) - b.val 1 = (b.val m.val - b.val 1) + (b.val n.val - b.val 1)
  rw [(prim_rule π b m.val n.val n.property).1]
  abel

theorem eval_identity : evaluateN π 1 = 0 := by
  ext b
  exact sub_self (b.val 1)

def evalSpace : Submodule K (Dual K (primitives π)) where
  carrier := Set.range (evaluateN π)
  add_mem' := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨x*y,eval_mul π x y⟩
  zero_mem' := ⟨1,eval_identity π⟩
  smul_mem' := by
    rintro a _ ⟨n,rfl⟩
    rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) a with rfl|rfl
    · rw [zero_smul]; exact ⟨1,eval_identity π⟩
    rw [one_smul]
    exact ⟨n,rfl⟩

def evaluateHom : π.ker →* Multiplicative (evalSpace π) where
  toFun n := Multiplicative.ofAdd ⟨evaluateN π n,⟨n,rfl⟩⟩
  map_one' := congrArg Multiplicative.ofAdd (Subtype.ext (eval_identity π))
  map_mul' m n := congrArg Multiplicative.ofAdd (Subtype.ext (eval_mul π m n))

theorem eval_surj : Function.Surjective (evaluateHom π) := by
  intro x
  obtain ⟨n,hn⟩ := x.toAdd.property
  exact ⟨n,congrArg Multiplicative.ofAdd (Subtype.ext hn : (⟨evaluateN π n,⟨n,rfl⟩⟩ : evalSpace π) = x.toAdd)⟩

theorem annihilator_bound [Finite G] [Finite J] (sur : Function.Surjective π) :
    finrank K (evalSpace π).dualCoannihilator ≤ finrank K (G → K) := by
  classical
  let s := Function.surjInv sur
  have sec (x : G) : π (s x) = x := Function.surjInv_eq sur x
  let f : (evalSpace π).dualCoannihilator →ₗ[K] (G → K) :=
    { toFun := fun b x => b.val.val (s x)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply LinearMap.finrank_le_finrank_of_injective (f:=f)
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro b hb
  apply Subtype.ext
  apply Subtype.ext
  ext x
  let y := s (π x)
  let n : π.ker := ⟨y⁻¹*x, by rw [MonoidHom.mem_ker,map_mul,map_inv,show π y = π x from sec _,inv_mul_cancel]⟩
  have z : b.val.val n.val - b.val.val 1 = 0 :=
    (Submodule.mem_dualCoannihilator _).mp b.property _ (show evaluateN π n ∈ evalSpace π from ⟨n,rfl⟩)
  have hy : b.val.val y = 0 := congrFun (mem_ker.mp hb) (π x)
  have h := (prim_rule π b.val y n.val n.property).1
  rw [show y * n.val = x from mul_inv_cancel_left y x,hy,z,add_zero] at h
  exact h

theorem five_term_bound [Finite G] [Finite J] (sur : Function.Surjective π) :
    hTwo G + hOne J ≤ hOne G + inflationRank π + finrank K (evalSpace π) := by
  have h := cochain_dim G
  have e := inflation_dimension π sur
  have a := annihilator_bound π sur
  have f := Subspace.finrank_add_finrank_dualCoannihilator_eq (evalSpace π)
  omega


end SawinGS
end

/-! The common kernel of the restricted primitives is normal. Factoring
it out turns the kernel of the original map into a central elementary group. -/
noncomputable section
namespace SawinGS
open Module
variable {G J : Type} [Group G] [Group J] (π : J →* G)

def cut : Subgroup J := (evaluateHom π).ker.map π.ker.subtype

theorem cut_le : cut π ≤ π.ker := by
  rintro x ⟨n,_,rfl⟩
  exact n.property

theorem cut_iff (n : π.ker) : n.val ∈ cut π ↔ evaluateN π n = 0 := by
  constructor
  · rintro ⟨m,hm,e⟩
    have eq : m = n := Subtype.ext e
    subst m
    exact congrArg (fun u : Multiplicative (evalSpace π) => u.toAdd.val)
      (MonoidHom.mem_ker.mp hm)
  intro h
  refine ⟨n,MonoidHom.mem_ker.mpr ?_,rfl⟩
  exact congrArg Multiplicative.ofAdd (Subtype.ext h : (⟨evaluateN π n,⟨n,rfl⟩⟩ : evalSpace π) = 0)

theorem cut_sq (x : J) (h : π x = 1) : x^2 ∈ cut π := by
  let n : π.ker := ⟨x,h⟩
  rw [sq]
  apply (cut_iff π (n*n)).mpr
  rw [eval_mul]
  ext b
  change evaluateN π n b + evaluateN π n b = 0
  rw [← two_mul,show (2:K) = 0 by decide,zero_mul]

theorem conj_eval (g : J) (n : π.ker) :
    ∃ m : π.ker, m.val = g*n.val*g⁻¹ ∧ evaluateN π m = evaluateN π n := by
  let m : π.ker := ⟨g*n.val*g⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp n.property,mul_one,mul_inv_cancel]⟩
  refine ⟨m,rfl,?_⟩
  ext b
  have l := (prim_rule π b g n.val n.property).1
  have r := (prim_rule π b g m.val m.property).2
  rw [show m.val*g = g*n.val from inv_mul_cancel_right _ _] at r
  exact add_left_cancel (r.symm.trans l)

theorem cut_normal : (cut π).Normal := by
  constructor
  intro x hx g
  let n : π.ker := ⟨x,cut_le π hx⟩
  obtain ⟨m,he,ev⟩ := conj_eval π g n
  change g*n.val*g⁻¹ ∈ cut π
  rw [← he,cut_iff,ev,← cut_iff]
  exact hx

theorem cut_comm (g x : J) (h : π x = 1) : g*x*g⁻¹*x⁻¹ ∈ cut π := by
  let n : π.ker := ⟨x,h⟩
  obtain ⟨m,he,ev⟩ := conj_eval π g n
  change g*n.val*g⁻¹*n.val⁻¹ ∈ cut π
  rw [← he]
  apply (cut_iff π (m*n⁻¹)).mpr
  rw [eval_mul,ev,← eval_mul,mul_inv_cancel,eval_identity]

theorem cut_card [Finite J] :
    Nat.card π.ker = 2^finrank K (evalSpace π) * Nat.card (cut π) := by
  let e := QuotientGroup.quotientKerEquivOfSurjective (G:=↥π.ker)
    (H:=Multiplicative (evalSpace π)) (evaluateHom π) (eval_surj π)
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (evaluateHom π).ker,
    Nat.card_congr e.toEquiv,cut,Subgroup.card_map_of_injective π.ker.subtype_injective]
  change Nat.card (evalSpace π) * _ = _
  rw [Module.natCard_eq_pow_finrank (K := K),Nat.card_eq_fintype_card,ZMod.card]

theorem quotient_bound [Finite J] [Finite G] (sur : Function.Surjective π)
    (small : inflationRank π ≤ hOne J + 2) :
    2^hTwo G * Nat.card (cut π) ≤ 2^(hOne G + 2) * Nat.card π.ker := by
  have f := five_term_bound π sur
  rw [cut_card,← mul_assoc,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))


end SawinGS
end

/-! Pass to a fixed field of bounded index, retaining the requested local conditions. -/
namespace SawinTower
open NumberField Module
open scoped NumberField
variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Field L] [NumberField L] [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]

theorem unramified_below (h : differentIdeal (𝓞 E) (𝓞 L) = ⊤) :
    differentIdeal (𝓞 E) (𝓞 F) = ⊤ := by
  let : IsScalarTower (𝓞 E) (𝓞 F) (𝓞 L) := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply E F L (x:E))
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 E) (𝓞 F) (𝓞 L)] at h
  apply (Ideal.map_eq_top_iff (algebraMap (𝓞 F) (𝓞 L)) (FaithfulSMul.algebraMap_injective _ _)
    (Algebra.IsIntegral.isIntegral (R := 𝓞 F))).mp
  exact top_unique (h.ge.trans Ideal.mul_le_right)
end SawinTower

/-! The genus field is unramified over the product quadratic field. -/
namespace SawinTower
open NumberField Polynomial
open scoped NumberField
variable {M E : Type} [Field M] [NumberField M] [Field E] [NumberField E] [Algebra E M]

theorem trivial_inertia_unramified [IsGalois E M]
    (h : ∀ (P : Ideal (𝓞 M)) [P.IsMaximal] (σ : Gal(M/E)),
      (∀ u : 𝓞 M, ∃ z ∈ P, (z:M) = σ (u:M) - u) → σ = 1) :
    differentIdeal (𝓞 E) (𝓞 M) = ⊤ := by
  classical
  by_contra bad
  obtain ⟨P,hP,hDP⟩ := Ideal.exists_le_maximal _ bad
  let : P.IsPrime := hP.isPrime
  let Q := P.under (𝓞 E)
  let : Q.IsMaximal := Ideal.IsMaximal.under (𝓞 E) P
  let : Q.IsPrime := (inferInstance : Q.IsMaximal).isPrime
  let : P.LiesOver Q := ⟨rfl⟩
  let : Finite Q.ResidueField := Finite.of_surjective
    (algebraMap (𝓞 E ⧸ Q) Q.ResidueField) (by
      intro z
      obtain ⟨x,rfl⟩ := Ideal.algebraMap_residueField_surjective Q z
      exact ⟨algebraMap (𝓞 E) (𝓞 E ⧸ Q) x,
        (IsScalarTower.algebraMap_apply (𝓞 E) (𝓞 E ⧸ Q) _ x).symm⟩)
  apply (not_dvd_differentIdeal_iff (A := 𝓞 E) (P := P)).mpr _ (Ideal.dvd_iff_le.mpr hDP)
  apply Ideal.ramificationIdx_eq_one_iff.mp
  let : MulSemiringAction Gal(M/E) (𝓞 M) :=
    IsIntegralClosure.MulSemiringAction (𝓞 E) E M (𝓞 M)
  let := IsGaloisGroup.of_isFractionRing Gal(M/E) (𝓞 E) (𝓞 M) E M
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx Q P Gal(M/E),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(M/E)) Q P]
  refine Nat.card_eq_one_iff_exists.mpr ⟨1,fun σ => Subtype.ext (h P σ.val ?_)⟩
  intro u
  refine ⟨σ.val • u - u,σ.property u,?_⟩
  exact congrArg (fun v : M => v - u) (algebraMap_galRestrict_apply (𝓞 E) σ.val u)
end SawinTower

namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField
variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Field L] [NumberField L] [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]
  [IsGalois E F] [IsGalois E L]

theorem restriction_card :
    Nat.card (AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)).ker = finrank F L := by
  let π := AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)
  let e := QuotientGroup.quotientKerEquivOfSurjective π (AlgEquiv.restrictNormalHom_surjective L)
  have eq := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
  rw [Nat.card_congr e.toEquiv,IsGalois.card_aut_eq_finrank,IsGalois.card_aut_eq_finrank,
    ← Module.finrank_mul_finrank E F L] at eq
  exact Nat.eq_of_mul_eq_mul_left finrank_pos eq.symm

theorem restrict_iff (σ : Gal(L/E)) :
    AlgEquiv.restrictNormalHom F σ = 1 ↔ ∀ x : F, σ (algebraMap F L x) = algebraMap F L x := by
  constructor
  · intro h x
    rw [← AlgEquiv.restrictNormal_commutes σ F x]
    change algebraMap F L ((AlgEquiv.restrictNormalHom F σ) x) = _
    rw [h]; rfl
  intro h
  ext x
  apply (algebraMap F L).injective
  exact (AlgEquiv.restrictNormal_commutes σ F x).trans (h x)

theorem central_of_cut {G A B : Type} [Group G] [Group A] [Group B]
    (π : A →* G) (ρ : A →* B) (sur : Function.Surjective ρ) (sub : cut π ≤ ρ.ker)
    (x : A) (hx : π x = 1) : (ρ x)^2 = 1 ∧ ρ x ∈ Subgroup.center B := by
  constructor
  · rw [← map_pow]
    exact sub (cut_sq π x hx)
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨g,rfl⟩ := sur y
  have eq : ρ (g*x*g⁻¹*x⁻¹) = 1 := sub (cut_comm π g x hx)
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [commutatorElement_def]
  simpa only [map_mul,map_inv] using eq

end SawinTower

/-! Killing one nonzero class strictly drops the inflation rank. -/
namespace SawinGS
open Module LinearMap
variable {G J U : Type} [Group G] [Group J] [Group U]
  (π : J →* G) (ρ : U →* J)

theorem inflated_cycles : inflated π ≤ twoCycles J := by
  rintro _ ⟨c,hc,rfl⟩ x y z
  simpa only [pull,coe_mk,AddHom.coe_mk,map_mul] using hc (π x) (π y) (π z)

theorem pull_boundary (c : J × J → K) (hc : c ∈ (boundary J).range) :
    pull ρ c ∈ (boundary U).range := by
  obtain ⟨b,rfl⟩ := hc
  refine ⟨b ∘ ρ,?_⟩
  ext ⟨x,y⟩
  change b (ρ y) - b (ρ (x*y)) + b (ρ x) = b (ρ y) - b (ρ x*ρ y) + b (ρ x)
  rw [map_mul]

theorem strict_drop [Finite J] [Finite U] (c : J × J → K)
    (hc : c ∈ inflated π) (ne : c ∉ (boundary J).range) (kill : pull ρ c ∈ (boundary U).range) :
    inflationRank (π.comp ρ) < inflationRank π := by
  let f := (boundary U).range.mkQ.comp (pull ρ)
  have h : inflated (π.comp ρ) = (inflated π).map (pull ρ) := by
    rw [inflated,inflated,← Submodule.map_comp]
    rfl
  have hlt : inflated π ⊓ (boundary J).range < inflated π ⊓ f.ker := by
    constructor
    · rintro x ⟨hx,bx⟩
      exact ⟨hx,(Submodule.Quotient.mk_eq_zero _).mpr (pull_boundary ρ x bx)⟩
    intro le
    exact ne (le (show c ∈ inflated π ⊓ f.ker from ⟨hc,(Submodule.Quotient.mk_eq_zero _).mpr kill⟩)).2
  have d := Submodule.finrank_lt_finrank_of_lt hlt
  have a := map_dim f (inflated π)
  have b := map_dim (boundary J).range.mkQ (inflated π)
  rw [Submodule.ker_mkQ] at b
  unfold inflationRank
  rw [h,← Submodule.map_comp]
  change finrank K ((inflated π).map f) < _
  omega


end SawinGS

/-! A square root trivializes a cocycle when its conjugates differ by
the squares of the prescribed factors. -/
noncomputable section
namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField

def paritySign (F : Type) [Field F] (a : K) : F := if a = 0 then 1 else -1

variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Field L] [NumberField L] [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]
  [IsGalois E F]

theorem sign_map {A B : Type} [Field A] [Field B] (f : A →+* B) (a : K) :
    f (paritySign A a) = paritySign B a := by
  unfold paritySign
  split <;> simp

theorem sign_equation (x y z t : K)
    (h : paritySign L z = paritySign L x * paritySign L y * paritySign L t) :
    y - z + x = t := by
  have cases2 : ∀ a : K, a = 0 ∨ a = 1 := by decide
  have ne : (1:L) ≠ -1 := by
    intro he
    have : (2:L) = 0 := by linear_combination he
    exact two_ne_zero this
  rcases cases2 x with rfl|rfl <;> rcases cases2 y with rfl|rfl <;>
    rcases cases2 z with rfl|rfl <;> rcases cases2 t with rfl|rfl <;>
    first | decide | simp [paritySign,ne,Ne.symm ne] at h

theorem sign_exists {a b : L} (h : a^2 = b^2) : ∃ t : K, a = paritySign L t * b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact ⟨0,by simp [paritySign,h]⟩
  · exact ⟨1,by simp [paritySign,h]⟩

theorem kill_by_square_root (c : Gal(F/E) × Gal(F/E) → K) (b : Gal(F/E) → F)
    (y : F) (nz : y ≠ 0) (sq : ∀ σ : Gal(F/E), σ y = (b σ)^2 * y)
    (cob : ∀ σ τ : Gal(F/E), b σ * σ (b τ) = paritySign F (c (σ,τ)) * b (σ*τ))
    (z : L) (hz : z^2 = algebraMap F L y) :
    pull (AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)) c ∈ (boundary Gal(L/E)).range := by
  let π := AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)
  let B := fun σ : Gal(L/E) => algebraMap F L (b (π σ))
  have zne : z ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide)] at hz
    exact nz ((map_eq_zero_iff _ (algebraMap F L).injective).mp hz.symm)
  have eq (σ : Gal(L/E)) (x : F) : σ (algebraMap F L x) = algebraMap F L ((π σ) x) :=
    (AlgEquiv.restrictNormal_commutes σ F x).symm
  have ev (σ : Gal(L/E)) : ∃ a : K, σ z = paritySign L a * (B σ*z) := by
    apply sign_exists
    rw [← map_pow,hz,eq,sq,map_mul,map_pow,mul_pow,hz]
  choose a ha using ev
  refine ⟨a,?_⟩
  ext ⟨σ,τ⟩
  apply sign_equation (L:=L) (a σ) (a τ) (a (σ*τ)) (c (π σ,π τ))
  have nzB : B (σ*τ) * z ≠ 0 := by
    intro h
    have h' := ha (σ*τ)
    rw [h,mul_zero] at h'
    exact zne ((map_eq_zero_iff _ (σ*τ).injective).mp h')
  have hb : B σ * σ (B τ) = paritySign L (c (π σ,π τ)) * B (σ*τ) := by
    unfold B
    rw [eq,← map_mul,cob,map_mul,sign_map,map_mul π]
  apply mul_right_cancel₀ nzB
  rw [← ha,AlgEquiv.mul_apply,ha τ,map_mul,show σ (paritySign L (a τ)) = _ from
      sign_map σ.toRingEquiv.toRingHom (a τ),map_mul,ha σ]
  linear_combination paritySign L (a σ) * paritySign L (a τ) * z * hb


end SawinTower
end

/-! An integral quadratic equation of unit discriminant at each finite
prime suffices. Its trace need not vanish, including in characteristic two. -/
namespace SawinTower
open NumberField Module Polynomial
open scoped NumberField
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

def GoodRoot (y : F) : Prop :=
  (∀ φ : F →+* ℂ, 0 ≤ (φ y).re) ∧
  ∀ P : Ideal (𝓞 F), P.IsMaximal → ∃ (a b : 𝓞 F) (v : F),
    v^2*y = ((a^2 - 4*b : 𝓞 F) : F) ∧ a^2 - 4*b ∉ P

theorem root_real [IsTotallyReal F] {y : F} (good : GoodRoot y) (z : L)
    (hz : z^2 = algebraMap F L y) (gen : Algebra.adjoin F {z} = ⊤) :
    IsTotallyReal L := by
  refine IsTotallyReal.mk fun w => InfinitePlace.isReal_iff.mpr ?_
  rw [NumberField.ComplexEmbedding.isReal_iff]
  let φ := InfinitePlace.embedding w
  let f := φ.comp (algebraMap F L)
  have hf := ComplexEmbedding.isReal_iff.mp (IsTotallyReal.complexEmbedding_isReal f)
  have fixed (t : F) : starRingEnd ℂ (φ (algebraMap F L t)) = φ (algebraMap F L t) :=
    RingHom.congr_fun hf t
  have he : (φ z)^2 = f y := by rw [← map_pow,hz]; rfl
  have h0 : (f y).im = 0 := Complex.conj_eq_iff_im.mp (fixed y)
  have re := congrArg Complex.re he
  have im := (congrArg Complex.im he).trans h0
  simp only [sq,Complex.mul_re,Complex.mul_im] at re im
  have hz' : starRingEnd ℂ (φ z) = φ z := by
    apply Complex.conj_eq_iff_im.mpr
    rcases mul_eq_zero.mp (show (φ z).re * (φ z).im = 0 by linarith) with h|h
    · nlinarith [good.1 f]
    exact h
  refine RingHom.ext fun x => ?_
  change starRingEnd ℂ (φ x) = φ x
  have mem : x ∈ Algebra.adjoin F {z} := by rw [gen]; trivial
  induction mem using Algebra.adjoin_induction with
  | mem t ht => rw [Set.mem_singleton_iff.mp ht]; exact hz'
  | algebraMap t => exact fixed t
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | mul x y _ _ hx hy => rw [map_mul,map_mul,hx,hy]

theorem integral_half (a b : 𝓞 F) (u : L)
    (hu : u^2 = algebraMap F L ((a^2 - 4*b : 𝓞 F) : F)) :
    IsIntegral ℤ ((algebraMap F L (a:F) + u)/2) := by
  let t := (algebraMap F L (a:F) + u)/2
  have hi : IsIntegral (𝓞 F) t := by
    refine ⟨(X^2 - (C a*X - C b) : (𝓞 F)[X]),?_,?_⟩
    · apply monic_X_pow_sub
      apply lt_of_le_of_lt (degree_sub_le _ _)
      exact max_lt (lt_of_le_of_lt (degree_C_mul_X_le _) (by norm_num))
        (lt_of_le_of_lt degree_C_le (by norm_num))
    change aeval t (X^2 - (C a*X - C b) : (𝓞 F)[X]) = 0
    simp only [map_sub,map_mul,map_pow,aeval_X,aeval_C]
    rw [IsScalarTower.algebraMap_apply (𝓞 F) F L,IsScalarTower.algebraMap_apply (𝓞 F) F L]
    change u^2 = algebraMap F L ((a:F)^2 - 4*(b:F)) at hu
    rw [map_sub,map_mul,map_pow,map_ofNat] at hu
    change t^2 - (algebraMap F L (a:F)*t - algebraMap F L (b:F)) = 0
    unfold t
    linear_combination hu / 4
  exact isIntegral_trans t hi

theorem root_unramified [IsGalois F L] {y : F} (good : GoodRoot y) (z : L)
    (hz : z^2 = algebraMap F L y) (gen : Algebra.adjoin F {z} = ⊤) :
    differentIdeal (𝓞 F) (𝓞 L) = ⊤ := by
  apply trivial_inertia_unramified
  intro P _ σ inertia
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top gen
  intro x hx
  rw [Set.mem_singleton_iff.mp hx]
  change σ z = z
  have s : (σ z)^2 = z^2 := by rw [← map_pow,hz,σ.commutes]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp s with h|h
  · exact h
  let Q := P.under (𝓞 F)
  let : P.LiesOver Q := ⟨rfl⟩
  obtain ⟨a,b,v,eq,unit⟩ := good.2 Q (Ideal.IsMaximal.under (𝓞 F) P)
  let u := algebraMap F L v * z
  have hu : u^2 = algebraMap F L ((a^2 - 4*b : 𝓞 F) : F) := by
    unfold u
    rw [mul_pow,hz,← map_pow,← map_mul,eq]
  obtain ⟨w,hw,ew⟩ := inertia ⟨_,integral_half a b u hu⟩
  have flip : σ u = -u := by unfold u; rw [map_mul,σ.commutes,h,mul_neg]
  have val : (w:L) = -u := by
    change (w:L) = σ ((algebraMap F L (a:F) + u)/2) - (algebraMap F L (a:F) + u)/2 at ew
    rw [ew,map_div₀,map_add,map_ofNat,σ.commutes,flip]
    ring
  have eqw : w^2 = algebraMap (𝓞 F) (𝓞 L) (a^2 - 4*b) := by
    apply Subtype.ext
    change (w:L)^2 = algebraMap F L ((a^2 - 4*b : 𝓞 F) : F)
    rw [val,neg_sq,hu]
  apply False.elim
  apply unit
  rw [Ideal.mem_of_liesOver P Q,← eqw,sq]
  exact P.mul_mem_left _ hw



end SawinTower

/-! Construct the field of one square root in an algebraic closure.
The degree may be one. Stability of the square class implies normality. -/
namespace SawinTower
open NumberField Module Polynomial SawinGS
open scoped NumberField IntermediateField
variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Field L] [NumberField L] [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]
  [IsGalois E F]

theorem root_normal {A : Type} [Field A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
    [Normal E A] (y : F) (b : Gal(F/E) → F) (sq : ∀ σ : Gal(F/E), σ y = (b σ)^2 * y)
    (z : A) (hz : z^2 = algebraMap F A y) : Normal E F⟮z⟯ := by
  apply IntermediateField.restrictScalars_normal.mp
  apply IntermediateField.normal_iff_forall_map_le'.mpr
  intro σ
  rintro _ ⟨x,hx,rfl⟩
  change σ x ∈ F⟮z⟯
  change x ∈ F⟮z⟯ at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem t ht =>
    rw [Set.mem_singleton_iff.mp ht]
    let w := algebraMap F A (b (σ.restrictNormal F)) * z
    have e : (σ z)^2 = w^2 := by
      unfold w
      rw [← map_pow,hz,← AlgEquiv.restrictNormal_commutes σ F,sq,map_mul,map_pow,mul_pow,hz]
    have hw : w ∈ F⟮z⟯ :=
      mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self F z)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
    · rwa [h]
    rw [h]
    exact neg_mem hw
  | algebraMap t =>
    rw [← AlgEquiv.restrictNormal_commutes σ F]
    exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx

theorem root_pgroup [IsGalois E L] (pg : IsPGroup 2 Gal(F/E))
    (deg : finrank F L ≤ 2) : IsPGroup 2 Gal(L/E) := by
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp pg
  rw [IsGalois.card_aut_eq_finrank] at hn
  apply IsPGroup.iff_card.mpr
  rw [IsGalois.card_aut_eq_finrank,← Module.finrank_mul_finrank E F L,hn]
  have hp : 0 < finrank F L := finrank_pos
  rcases (show finrank F L = 1 ∨ finrank F L = 2 by omega) with h|h
  · exact ⟨n,by rw [h,mul_one]⟩
  exact ⟨n+1,by rw [pow_succ,h]⟩

theorem root_different (e : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (f : differentIdeal (𝓞 F) (𝓞 L) = ⊤) : differentIdeal (𝓞 E) (𝓞 L) = ⊤ := by
  let : IsScalarTower (𝓞 E) (𝓞 F) (𝓞 L) := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply E F L (x:E))
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 E) (𝓞 F) (𝓞 L),e,f,Ideal.map_top,Ideal.top_mul]
end SawinTower

/-! A new square root from the ground field supplies a character that
cannot descend. In this branch the rank of H¹ increases. -/
noncomputable section
namespace SawinGS
open Module LinearMap
variable {G J U : Type} [Group G] [Group J] [Group U] (π : J →* G) (ρ : U →* J)

def pullChar : characters G →ₗ[K] characters J where
  toFun b := ⟨fun x => b.val (π x),fun g h => by dsimp only; rw [map_mul]; exact b.property _ _⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem pullChar_inj (sur : Function.Surjective π) : Function.Injective (pullChar π) := by
  intro b c h
  apply Subtype.ext
  ext x
  obtain ⟨y,rfl⟩ := sur x
  exact congrFun (congrArg Subtype.val h) y

theorem one_mono [Finite G] [Finite J] (sur : Function.Surjective π) :
    hOne G ≤ hOne J := finrank_le_finrank_of_injective (pullChar_inj π sur)

theorem inflation_mono [Finite J] [Finite U] : inflationRank (π.comp ρ) ≤ inflationRank π := by
  let f := (boundary U).range.mkQ.comp (pull ρ)
  have h : inflated (π.comp ρ) = (inflated π).map (pull ρ) := by
    rw [inflated,inflated,← Submodule.map_comp]
    rfl
  have le : inflated π ⊓ (boundary J).range ≤ inflated π ⊓ f.ker := by
    rintro x ⟨hx,bx⟩
    exact ⟨hx,(Submodule.Quotient.mk_eq_zero _).mpr (pull_boundary ρ x bx)⟩
  have d := Submodule.finrank_mono le
  have a := map_dim f (inflated π)
  have b := map_dim (boundary J).range.mkQ (inflated π)
  rw [Submodule.ker_mkQ] at b
  unfold inflationRank
  rw [h,← Submodule.map_comp]
  change finrank K ((inflated π).map f) ≤ _
  omega
end SawinGS

namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField
variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Field L] [NumberField L] [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]
  [IsGalois E F] [IsGalois E L]

theorem new_character (x : E) (missing : ∀ t : F, t^2 ≠ algebraMap E F x)
    (z : L) (hz : z^2 = algebraMap F L (algebraMap E F x)) :
    hOne Gal(F/E) < hOne Gal(L/E) := by
  let π := AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)
  have sur : Function.Surjective π := AlgEquiv.restrictNormalHom_surjective L
  have nz : z ≠ 0 := by
    intro he
    apply missing 0
    apply (algebraMap F L).injective
    rw [map_pow,map_zero,← hz,he]
  rw [← IsScalarTower.algebraMap_apply] at hz
  have e (σ : Gal(L/E)) : ∃ t : K, σ z = paritySign L t * z := by
    apply sign_exists
    rw [← map_pow,hz,σ.commutes]
  choose a ha using e
  have ch : a ∈ characters Gal(L/E) := by
    intro σ τ
    have eq : paritySign L (a (σ*τ)) = paritySign L (a σ) * paritySign L (a τ) * paritySign L 0 := by
      apply mul_right_cancel₀ nz
      rw [← ha,AlgEquiv.mul_apply,ha τ,map_mul,
        show σ (paritySign L (a τ)) = _ from sign_map σ.toRingEquiv.toRingHom (a τ),ha σ,
        show paritySign L 0 = (1:L) by simp [paritySign]]
      ring
    have h := sign_equation _ _ _ _ eq
    linear_combination -h
  have proper : (LinearMap.range (pullChar π)) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro top
    obtain ⟨b,hb⟩ := (show (⟨a,ch⟩ : characters Gal(L/E)) ∈ LinearMap.range (pullChar π) by rw [top]; trivial)
    let : IsGalois F L := IsGalois.tower_top_of_isGalois E F L
    have hfix : ∀ τ : Gal(L/F), τ z = z := by
      intro τ
      have eπ : π (τ.restrictScalars E) = 1 := (restrict_iff (F:=F) _).mpr (fun y => τ.commutes y)
      have v : b.val (π (τ.restrictScalars E)) = a (τ.restrictScalars E) :=
        congrFun (congrArg Subtype.val hb) _
      have h0 := b.property 1 1
      rw [one_mul] at h0
      rw [eπ,show b.val 1 = 0 by linear_combination -h0] at v
      change (τ.restrictScalars E) z = z
      rw [ha,← v]; simp [paritySign]
    obtain ⟨t,ht⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F:=F) z).mpr hfix
    apply missing t
    apply (algebraMap F L).injective
    rw [map_pow,ht,hz,IsScalarTower.algebraMap_apply E F L]
  have dim := Submodule.finrank_lt_finrank_of_lt proper
  rw [finrank_top, LinearMap.finrank_range_of_inj (pullChar_inj π sur)] at dim
  exact dim


end SawinTower
end

namespace SawinTower
open NumberField Module Polynomial SawinGS
open scoped NumberField IntermediateField
set_option maxHeartbeats 1500000 in
theorem root_extension {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [IsTotallyReal F] [Algebra E F] [IsGalois E F] (pg : IsPGroup 2 Gal(F/E))
    (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (y : F) (b : Gal(F/E) → F) (good : GoodRoot y) (sq : ∀ σ : Gal(F/E), σ y = (b σ)^2 * y) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsTotallyReal L)
      (_ : Algebra E L) (_ : Algebra F L) (_ : IsScalarTower E F L) (_ : IsGalois E L),
      IsPGroup 2 Gal(L/E) ∧ differentIdeal (𝓞 E) (𝓞 L) = ⊤ ∧ ∃ w : L, w^2 = algebraMap F L y := by
  let A := AlgebraicClosure F
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F A y) (by decide : 0 < 2)
  let L := F⟮z⟯
  have hi := Algebra.IsIntegral.isIntegral (R:=F) z
  let : FiniteDimensional F L := (IntermediateField.adjoin.powerBasis hi).finite
  let : NumberField L := NumberField.of_module_finite F L
  let : Normal E L := root_normal y b sq z hz
  let : IsGalois E L := IsGalois.mk
  let : IsGalois F L := IsGalois.tower_top_of_isGalois E F L
  let w := (IntermediateField.adjoin.powerBasis hi).gen
  have hw : w^2 = algebraMap F L y := by
    apply Subtype.ext
    exact hz
  have gen : Algebra.adjoin F {w} = ⊤ := (IntermediateField.adjoin.powerBasis hi).adjoin_gen_eq_top
  let : IsTotallyReal L := root_real good w hw gen
  have deg : finrank F L ≤ 2 := by
    let f : F[X] := X^2 - C y
    have van : aeval z f = 0 := by simp [f,hz]
    have mon : f.Monic := monic_X_pow_sub_C _ (by decide)
    rw [show finrank F L = _ from IntermediateField.adjoin.finrank hi]
    exact (natDegree_le_of_dvd (minpoly.dvd F z van) mon.ne_zero).trans
      (le_of_eq natDegree_X_pow_sub_C)
  exact ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,root_pgroup pg deg,root_different ur (root_unramified good w hw gen),
    w,hw⟩


end SawinTower

open NumberField Module SawinGS SawinTower
open scoped NumberField

set_option maxHeartbeats 3500000 in
theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R4_H1_R1_H1_R1.H3 := by
  classical
  intro E F _ _ _ _ _ _ _ _ base pg ur
  dsimp only
  intro B C D hb hc hd
  have eb : B = characters Gal(F/E) := by ext b; exact hb b
  have ec : C = twoCycles Gal(F/E) := by ext c; exact hc c
  have ed : D = boundary Gal(F/E) := by
    apply LinearMap.ext
    intro b
    funext p
    exact hd b p.1 p.2
  subst B C D
  let attainable : ℕ → Prop := fun n =>
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsTotallyReal L)
      (_ : Algebra E L) (_ : Algebra F L) (_ : IsScalarTower E F L) (_ : IsGalois E L),
      IsPGroup 2 Gal(L/E) ∧ differentIdeal (𝓞 E) (𝓞 L) = ⊤ ∧
      inflationRank (AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)) - hOne Gal(L/E) = n
  classical
  have ex : ∃ n, attainable n := ⟨_,F,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,pg,ur,rfl⟩
  obtain ⟨L,fL,nL,rL,aL,bL,tL,gL,pL,uL,rank⟩ := Nat.find_spec ex
  let π := AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)
  by_cases small : inflationRank π ≤ hOne Gal(L/E) + 2
  · let H := cut π
    let : H.Normal := cut_normal π
    let J := IntermediateField.fixedField H
    let : NumberField J := NumberField.of_module_finite E J
    let : IsTotallyReal J := IsTotallyReal.of_algebra J L
    let : IsGalois E J := IsGalois.of_fixedField_normal_subgroup H
    have fix (x : F) : algebraMap F L x ∈ J := by
      apply (IntermediateField.mem_fixedField_iff H _).mpr
      intro σ hσ
      exact (restrict_iff (F:=F) σ).mp (cut_le π hσ) x
    let φ : F →ₐ[E] J := (IsScalarTower.toAlgHom E F L).codRestrict J.toSubalgebra fix
    let : Algebra F J := φ.toRingHom.toAlgebra
    let : IsScalarTower E F J := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
    let : IsScalarTower F J L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let ρ := AlgEquiv.restrictNormalHom J (F:=E) (K₁:=L)
    have sur : Function.Surjective ρ := AlgEquiv.restrictNormalHom_surjective L
    refine ⟨J,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,pL.of_surjective ρ sur,unramified_below (F:=J) uL,Or.inl ⟨?_,?_⟩⟩
    · intro σ
      obtain ⟨x,hx⟩ := sur (σ.restrictScalars E)
      have hπ : π x = 1 := by
        apply (restrict_iff (F:=F) x).mpr
        intro y
        rw [IsScalarTower.algebraMap_apply F J L,← AlgEquiv.restrictNormal_commutes x J]
        change algebraMap J L (ρ x (algebraMap F J y)) = _
        rw [hx]
        exact congrArg (algebraMap J L) (σ.commutes y)
      have sub : H ≤ ρ.ker := by
        intro τ ht
        apply (restrict_iff (F:=J) τ).mpr
        exact fun y => (IntermediateField.mem_fixedField_iff H _).mp y.property τ ht
      have h := central_of_cut π ρ sur sub x hπ
      rw [hx] at h
      refine ⟨?_,h.2⟩
      apply AlgEquiv.restrictScalars_injective E
      exact (map_pow (AlgEquiv.restrictScalarsHom E (S:=F) (A:=J)) σ 2).trans h.1
    have h := quotient_bound π (AlgEquiv.restrictNormalHom_surjective L) small
    have rank : Nat.card (cut π) = finrank J L := (IntermediateField.finrank_fixedField_eq_card H).symm
    rw [rank,show Nat.card π.ker = finrank F L from restriction_card (E:=E),
      ← Module.finrank_mul_finrank F J L,← mul_assoc] at h
    exact Nat.le_of_mul_le_mul_right h finrank_pos
  refine ⟨L,fL,nL,rL,aL,bL,tL,gL,pL,uL,Or.inr ?_⟩
  have minimal (U : Type) [fU : Field U] [nU : NumberField U] [rU : IsTotallyReal U]
      [aU : Algebra E U] [Algebra L U] [IsScalarTower E L U] [gU : IsGalois E U]
      (pU : IsPGroup 2 Gal(U/E)) (uU : differentIdeal (𝓞 E) (𝓞 U) = ⊤) :
      let ρ := AlgEquiv.restrictNormalHom L (F:=E) (K₁:=U)
      hOne Gal(U/E) ≤ hOne Gal(L/E) ∧ inflationRank π ≤ inflationRank (π.comp ρ) := by
    let ρ := AlgEquiv.restrictNormalHom L (F:=E) (K₁:=U)
    let : Algebra F U := ((algebraMap L U).comp (algebraMap F L)).toAlgebra
    let : IsScalarTower F L U := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let : IsScalarTower E F U := IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply E L U, IsScalarTower.algebraMap_apply E F L]
      rfl
    have eq : AlgEquiv.restrictNormalHom F (F:=E) (K₁:=U) = π.comp ρ := by
      ext σ x
      apply (algebraMap F U).injective
      refine (AlgEquiv.restrictNormal_commutes σ F x).trans ?_
      rw [IsScalarTower.algebraMap_apply F L U,IsScalarTower.algebraMap_apply F L U]
      exact ((congrArg (algebraMap L U) (AlgEquiv.restrictNormal_commutes (ρ σ) F x)).trans
        (AlgEquiv.restrictNormal_commutes σ L (algebraMap F L x))).symm
    have m : attainable (inflationRank (π.comp ρ) - hOne Gal(U/E)) :=
      ⟨U,fU,nU,rU,aU,inferInstance,inferInstance,gU,pU,uU,by rw [eq]⟩
    have d := Nat.find_min' ex m
    change inflationRank π - hOne Gal(L/E) = _ at rank

    have more := one_mono ρ (AlgEquiv.restrictNormalHom_surjective U)
    have less := inflation_mono π ρ
    have cmp : inflationRank π - hOne Gal(L/E) ≤ inflationRank (π.comp ρ) - hOne Gal(U/E) := rank.trans_le d
    change hOne Gal(U/E) ≤ hOne Gal(L/E) ∧ inflationRank π ≤ inflationRank (π.comp ρ)
    change ¬ inflationRank π ≤ hOne Gal(L/E) + 2 at small
    omega
  constructor
  · intro x good
    by_contra! missing
    obtain ⟨U,fU,nU,rU,aU,bU,tU,gU,pU,uU,w,hw⟩ :=
      root_extension pL uL (algebraMap E L x) (fun _ => 1) good (by intro σ; simp [σ.commutes])
    exact (not_lt_of_ge (minimal U pU uU).1) (new_character x missing w hw)
  let Q := (boundary Gal(L/E)).range.mkQ
  let W := (inflated π).map Q
  have big : 4 * Nat.card {b : Gal(L/E) → K // ∀ g h, b (g*h) = b g + b h} < Nat.card W := by
    change 4 * Nat.card (characters Gal(L/E)) < Nat.card W
    have wc : Nat.card W = 2^finrank K W := by
      rw [Module.natCard_eq_pow_finrank (K:=K),Nat.card_eq_fintype_card,ZMod.card]
    rw [wc,Module.natCard_eq_pow_finrank (K:=K),
      Nat.card_eq_fintype_card,ZMod.card,mul_comm,show 4 = (2:ℕ)^2 by decide,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (lt_of_not_ge small)
  let : Finite W := Nat.finite_of_card_ne_zero (Nat.ne_of_gt ((Nat.zero_le _).trans_lt big))
  have reps (i : W) : ∃ c ∈ inflated π, Q c = i.val := i.property
  choose c mem eq using reps
  refine ⟨W,inferInstance,c,fun i => inflated_cycles π (mem i),big,?_⟩
  rintro i j ne ⟨y,b,nz,good,sq,cob⟩
  have nc : c i - c j ∉ (boundary Gal(L/E)).range := by
    intro h
    apply ne
    apply Subtype.ext
    rw [← eq,← eq,← sub_eq_zero,← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr h
  obtain ⟨U,fU,nU,rU,aU,bU,tU,gU,pU,uU,w,hw⟩ := root_extension pL uL y b good sq
  have kill := kill_by_square_root (c i - c j) b y nz sq cob w hw
  exact (not_lt_of_ge (minimal U pU uU).2)
    (strict_drop π _ _ ((inflated π).sub_mem (mem i) (mem j)) nc kill)
