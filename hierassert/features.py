"""Resolve case-declared optional features against elaborated parameters."""


def verification_features(design):
    features = []
    for feature in design.case.get("verification_features", []):
        scope = feature["scope"]
        parameters = feature["any_enabled"]
        values = {name: design.parameters.get(scope, {}).get(name, "") for name in parameters}
        if not values or any(not bits or set(bits) - {"0", "1"} for bits in values.values()):
            raise ValueError(f"Missing or unknown feature parameter for {feature['name']} in {scope}")
        features.append({
            "name": feature["name"],
            "scope": scope,
            "enabled": any("1" in bits for bits in values.values()),
            "parameters": values,
        })
    return features
